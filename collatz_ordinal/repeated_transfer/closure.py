"""A hierarchy of total partial selectors with a fixed original target.

An initial phase can increase the checkpoint.  Subsequently each successful
source certificate strictly lowers the current checkpoint, even when it
remains above the original target.  Source lookup uses a strictly lower
hierarchy level.  Neither loop termination nor recursion uses Collatz.

The implementation has no user-supplied step fuel.  A coverage gap is a
normal result.  All successful outputs pass the earlier affine checker.
"""

from __future__ import annotations

from collections import OrderedDict
from dataclasses import asdict, dataclass, field

from collatz_ordinal.arithmetic.certificates import Certificate, check_certificate
from collatz_ordinal.switching_families.families import (
    Phase, maximal_odd_even_phase, select_certificate as base_selector,
)
from collatz_ordinal.transport.transport import (
    Selection, TransportCertificate, check_transport, contains, make_transport,
)


@dataclass(frozen=True)
class SourceUse:
    source_level: int
    source_name: str
    start: int
    endpoint: int
    certificate: Certificate
    used_word: str

    def as_dict(self):
        return asdict(self)


@dataclass(frozen=True)
class TransferWitness:
    anchor: int
    level: int
    phase: Phase
    phase_used: str
    sources: tuple[SourceUse, ...]
    endpoint: int
    transport: TransportCertificate
    target: str = "original_start"

    def as_dict(self):
        return {
            "anchor": self.anchor, "level": self.level,
            "phase": self.phase.as_dict(), "phase_used": self.phase_used,
            "sources": [s.as_dict() for s in self.sources],
            "endpoint": self.endpoint, "transport": self.transport.as_dict(),
            "target": self.target,
        }


@dataclass(frozen=True)
class Resolution:
    selection: Selection
    level: int
    anchor: int
    initial_checkpoint: int | None = None
    checkpoints: tuple[int, ...] = ()
    gap_at: int | None = None
    witness: TransferWitness | None = None

    @property
    def certificate(self):
        return self.selection.certificate

    def as_dict(self, include_witness: bool = True):
        result = {
            "selection": self.selection.as_dict(), "level": self.level,
            "anchor": self.anchor, "initial_checkpoint": self.initial_checkpoint,
            "checkpoints": list(self.checkpoints), "gap_at": self.gap_at,
        }
        if include_witness:
            result["witness"] = self.witness.as_dict() if self.witness else None
        return result


@dataclass(frozen=True)
class WitnessCheck:
    accepted: bool
    reason: str
    sources_checked: int = 0
    required_depth: int | None = None
    source_provenance_checked: bool = False


def dependency_rank(kind: str, level: int, value: int) -> tuple[int, int]:
    """Return coefficients of omega*a+b for a recursive invocation.

This is a rank on call dependencies, not on interpreter return events.
Resolve(level,n) has stage 2*level+1; Drain(level,N,y) stage 2*level.
"""
    if kind not in ("resolve", "drain"):
        raise ValueError("kind must be resolve or drain")
    if type(level) is not int or level < (1 if kind == "drain" else 0):
        raise ValueError("invalid hierarchy level")
    if type(value) is not int or value < 1:
        raise ValueError("value must be a positive integer")
    return (2 * level + (kind == "resolve"), value)


def trace_to_target(start: int, word: str, target: int) -> tuple[int, str]:
    """Replay ONLY the supplied finite guarded word, clipping at x<target.

This bounded local replay prevents a source certificate from skipping an
earlier successful visit below the retained target and returning above it.
"""
    if type(start) is not int or start < 1 or type(target) is not int or target < 2:
        raise ValueError("positive start and target>=2 required")
    if type(word) is not str or not word or any(c not in "01" for c in word):
        raise ValueError("a nonempty parity word is required")
    current = start
    for position, character in enumerate(word):
        if current == 1:
            raise ValueError("an execution cannot continue after 1")
        if int(character) != current % 2:
            raise ValueError("word parity guard does not apply")
        current = (3 * current + 1) // 2 if character == "1" else current // 2
        if current < target:
            return current, word[:position + 1]
    return current, word


def check_witness(witness: TransferWitness, verify_provenance: bool = True) -> WitnessCheck:
    """Recheck every source, dependency, class guard, and final inequality.

    The input proof is not trusted.  Source certificates are checked by the
    earlier checker; by default each is also matched against the claimed
    lower-level selector.  With verify_provenance=False the result establishes
    arithmetic transfer soundness only, not membership in this exact grammar.
    The chosen cylinder has least input anchor, so positive affine prefixes
    preserve all source lower bounds.
"""
    if not isinstance(witness, TransferWitness):
        return WitnessCheck(False, "expected a transfer witness")
    if type(verify_provenance) is not bool:
        return WitnessCheck(False, "provenance option must be Boolean")
    n, level = witness.anchor, witness.level
    if type(n) is not int or n <= 1 or n % 2 == 0:
        return WitnessCheck(False, "phase anchor must be odd and greater than one")
    if type(level) is not int or level < 1 or witness.target != "original_start":
        return WitnessCheck(False, "invalid level or changed original target")
    if (not isinstance(witness.phase, Phase)
            or any(type(getattr(witness.phase, key)) is not int for key in
                   ("start", "odd_run", "even_run", "odd_run_endpoint", "endpoint"))
            or witness.phase != maximal_odd_even_phase(n)):
        return WitnessCheck(False, "claimed actual maximal phase is incorrect")
    if not isinstance(witness.sources, tuple):
        return WitnessCheck(False, "source uses must be a finite tuple")
    try:
        current, used = trace_to_target(n, witness.phase.word, n)
    except (ValueError, TypeError):
        return WitnessCheck(False, "invalid initial phase replay")
    if used != witness.phase_used:
        return WitnessCheck(False, "initial phase was not clipped at the original target")
    words = [used]
    position = len(used)
    # The extra bit preserves the odd endpoint, and hence maximality of
    # the initial even run, throughout the lifted cylinder.
    depth = max(n.bit_length(), len(witness.phase.word) + 1)
    if dependency_rank("drain", level, max(current, 1)) >= dependency_rank("resolve", level, n):
        return WitnessCheck(False, "initial phase dependency does not decrease")
    for source in witness.sources:
        if current < n:
            return WitnessCheck(False, "source occurs after the target was reached")
        if not isinstance(source, SourceUse):
            return WitnessCheck(False, "malformed source use")
        if type(source.source_level) is not int or source.source_level != level - 1:
            return WitnessCheck(False, "recursive source must have a strictly lower level")
        if type(source.start) is not int or source.start != current:
            return WitnessCheck(False, "source starts at the wrong checkpoint")
        if not isinstance(source.certificate, Certificate):
            return WitnessCheck(False, "source certificate has the wrong type")
        if not check_certificate(source.certificate).accepted or not contains(source.certificate, current):
            return WitnessCheck(False, "source certificate or its lower-bound/residue guard fails")
        if verify_provenance:
            actual_source = resolve(current, source.source_level).selection
            if (actual_source.status != "certified"
                    or actual_source.certificate != source.certificate
                    or actual_source.source != source.source_name):
                return WitnessCheck(False, "source does not come from the claimed lower-level selector")
        if dependency_rank("resolve", source.source_level, current) >= dependency_rank("drain", level, current):
            return WitnessCheck(False, "source call dependency does not decrease")
        depth = max(depth, position + source.certificate.depth)
        try:
            endpoint, used = trace_to_target(current, source.certificate.word, n)
        except (ValueError, TypeError):
            return WitnessCheck(False, "source parity replay failed")
        if source.used_word != used or type(source.endpoint) is not int or source.endpoint != endpoint:
            return WitnessCheck(False, "source endpoint or clipped word is wrong")
        if endpoint >= current:
            return WitnessCheck(False, "source does not lower the current checkpoint")
        if endpoint >= n and dependency_rank("drain", level, endpoint) >= dependency_rank("drain", level, current):
            return WitnessCheck(False, "continuation dependency does not decrease")
        words.append(used)
        position += len(used)
        current = endpoint
    if type(witness.endpoint) is not int or current != witness.endpoint or not 1 <= current < n:
        return WitnessCheck(False, "final endpoint does not close the original target")
    if not isinstance(witness.transport, TransportCertificate):
        return WitnessCheck(False, "missing composed transport")
    certificate = witness.transport.certificate
    if not isinstance(certificate, Certificate):
        return WitnessCheck(False, "composed certificate has the wrong type")
    try:
        checked = check_transport(witness.transport)
    except (TypeError, ValueError, AttributeError, KeyError):
        return WitnessCheck(False, "malformed composed transport fields")
    if not checked.accepted:
        return WitnessCheck(False, "composed original-target certificate rejected: " + checked.reason)
    if (certificate.residue, certificate.least, certificate.lower_bound) != (n, n, 2):
        return WitnessCheck(False, "lifted cylinder must retain the original least input")
    if certificate.depth < depth or certificate.word != "".join(words):
        return WitnessCheck(False, "lifted cylinder lost a guard or changed the composed word")
    return WitnessCheck(True, "all guards, dependencies, and original-target descent verified",
                        len(witness.sources), depth, verify_provenance)


def _closed(n: int, level: int, phase: Phase, phase_used: str,
            sources: list[SourceUse], checkpoints: list[int], depth: int) -> Resolution:
    words = [phase_used] + [source.used_word for source in sources]
    transport = make_transport(max(depth, sum(map(len, words))), n, words)
    witness = TransferWitness(n, level, phase, phase_used, tuple(sources), checkpoints[-1], transport)
    # These sources have just been obtained from the actual lower-level
    # evaluator.  The public checker additionally supports provenance replay.
    checked = check_witness(witness, verify_provenance=False)
    if not checked.accepted:
        raise AssertionError(checked.reason)
    selection = Selection("certified", f"repeated_transfer_level_{level}", transport, 0)
    return Resolution(selection, level, n, phase.endpoint, tuple(checkpoints), None, witness)


@dataclass
class _Frame:
    n: int
    level: int
    stage: str = "start"
    phase: Phase | None = None
    phase_used: str = ""
    current: int = 0
    checkpoints: list[int] = field(default_factory=list)
    depth: int = 0
    position: int = 0
    sources: list[SourceUse] = field(default_factory=list)


_CACHE: OrderedDict[tuple[int, int], Resolution] = OrderedDict()
_CACHE_SIZE = 8192


def clear_cache() -> None:
    _CACHE.clear()


def _remember(key: tuple[int, int], result: Resolution) -> None:
    _CACHE[key] = result
    _CACHE.move_to_end(key)
    if len(_CACHE) > _CACHE_SIZE:
        _CACHE.popitem(last=False)


def resolve(n: int, level: int = 1) -> Resolution:
    """Resolve an input at a finite structural level, or expose a source gap.

    Totality is by the typed dependency rank in RESULTS.md.  An explicit
    evaluation stack avoids a Python recursion-limit restriction on levels.
    Same-level descending continuations use a loop.  level is a hierarchy
    index, not a raw orbit-step bound.  Gaps remain a normal possible result.
"""
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")
    if type(level) is not int or level < 0:
        raise ValueError("level must be a nonnegative integer")
    stack = [_Frame(n, level)]
    returned: Resolution | None = None

    def finish(result: Resolution) -> None:
        nonlocal returned
        frame = stack.pop()
        _remember((frame.n, frame.level), result)
        returned = result

    while stack:
        frame = stack[-1]
        if frame.stage == "start":
            key = (frame.n, frame.level)
            if key in _CACHE:
                finish(_CACHE[key])
            elif frame.n == 1:
                finish(Resolution(Selection("terminal", "one", None, 0), frame.level, 1))
            elif frame.level == 0:
                selection = base_selector(frame.n, fallback_steps=0)
                finish(Resolution(selection, 0, frame.n,
                                  gap_at=frame.n if selection.status == "coverage_gap" else None))
            else:
                frame.stage = "inherit"
                assert dependency_rank("resolve", frame.level - 1, frame.n) < dependency_rank("resolve", frame.level, frame.n)
                stack.append(_Frame(frame.n, frame.level - 1))
        elif frame.stage == "inherit":
            assert returned is not None
            if returned.selection.status != "coverage_gap":
                finish(returned)
                continue
            # Level zero covers every even start and every 1 mod4 start.
            frame.phase = maximal_odd_even_phase(frame.n)
            frame.current, frame.phase_used = trace_to_target(frame.n, frame.phase.word, frame.n)
            frame.checkpoints = [frame.n, frame.current]
            frame.depth = max(frame.n.bit_length(), len(frame.phase.word) + 1)
            frame.position = len(frame.phase_used)
            assert dependency_rank("drain", frame.level, frame.current) < dependency_rank("resolve", frame.level, frame.n)
            if frame.current < frame.n:
                finish(_closed(frame.n, frame.level, frame.phase, frame.phase_used,
                               frame.sources, frame.checkpoints, frame.depth))
            else:
                frame.stage = "drain"
        elif frame.stage == "drain":
            # Variant current-n is nonnegative and each continuation lowers
            # it, independently of any resets inside a certified block.
            assert dependency_rank("resolve", frame.level - 1, frame.current) < dependency_rank("drain", frame.level, frame.current)
            frame.stage = "source"
            stack.append(_Frame(frame.current, frame.level - 1))
        elif frame.stage == "source":
            assert returned is not None and frame.phase is not None
            selection = returned.selection
            if selection.status != "certified":
                gap = Selection("coverage_gap", f"source_gap_at_level_{frame.level - 1}", None, 0)
                finish(Resolution(gap, frame.level, frame.n, frame.phase.endpoint,
                                  tuple(frame.checkpoints), frame.current))
                continue
            certificate = selection.certificate
            assert certificate is not None and contains(certificate, frame.current)
            frame.depth = max(frame.depth, frame.position + certificate.depth)
            endpoint, used = trace_to_target(frame.current, certificate.word, frame.n)
            if endpoint >= frame.current:
                raise AssertionError("accepted source failed strict checkpoint descent")
            frame.sources.append(SourceUse(frame.level - 1, selection.source,
                                           frame.current, endpoint, certificate, used))
            frame.checkpoints.append(endpoint)
            frame.position += len(used)
            if endpoint >= frame.n:
                assert dependency_rank("drain", frame.level, endpoint) < dependency_rank("drain", frame.level, frame.current)
            frame.current = endpoint
            if endpoint < frame.n:
                finish(_closed(frame.n, frame.level, frame.phase, frame.phase_used,
                               frame.sources, frame.checkpoints, frame.depth))
            else:
                frame.stage = "drain"
        else:
            raise AssertionError("unknown evaluator frame state")
    assert returned is not None
    return returned


def select_certificate(n: int, level: int = 1) -> Selection:
    return resolve(n, level).selection
