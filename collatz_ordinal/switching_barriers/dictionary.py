"""Finite-dictionary geometry; all claims have their scope in REPORT.md.

A dictionary operation applies one compatible expanding word, or its maximal
consecutive collapse. Halting because no dictionary word applies is not a
proof that the underlying Collatz trajectory has reached 1.
"""
from dataclasses import dataclass
from collatz_ordinal.arithmetic.certificates import affine_word
from collatz_ordinal.obligations.pumps import ExpandingBlock, collapse, valuation_two


def signed_v2(n: int) -> int:
    if type(n) is not int or n == 0:
        raise ValueError("a nonzero integer is required")
    return valuation_two(abs(n))


def blocks(words: tuple[str, ...]) -> tuple[ExpandingBlock, ...]:
    if not words or len(set(words)) != len(words):
        raise ValueError("a nonempty dictionary of distinct words is required")
    return tuple(ExpandingBlock.from_word(word) for word in words)


def coupling(first: ExpandingBlock, second: ExpandingBlock) -> int:
    return first.delta * second.offset - second.delta * first.offset


def common_prefix_length(first: str, second: str) -> int:
    result = 0
    for left, right in zip(first, second):
        if left != right:
            break
        result += 1
    return result


def is_prefix_free(words: tuple[str, ...]) -> bool:
    return len(set(words)) == len(words) and not any(
        first != second and second.startswith(first)
        for first in words for second in words
    )


def common_center_rank(words: tuple[str, ...], n: int) -> int:
    dictionary = blocks(words)
    first = dictionary[0]
    if any(coupling(first, other) != 0 for other in dictionary[1:]):
        raise ValueError("the dictionary does not have a common fixed point")
    value = valuation_two(first.defect(n))
    if any(valuation_two(other.defect(n)) != value for other in dictionary):
        raise AssertionError("odd-unit common-center identity failed")
    return value


def exact_valuation_vector(words: tuple[str, ...], n: int) -> tuple[int, ...]:
    return tuple(valuation_two(block.defect(n)) for block in blocks(words))


def repeat_vector(words: tuple[str, ...], n: int) -> tuple[int, ...]:
    return tuple(block.rank(n) for block in blocks(words))


def common_center_step(words: tuple[str, ...], chosen: str, n: int) -> dict:
    if chosen not in words:
        raise ValueError("the chosen word is outside the dictionary")
    before = common_center_rank(words, n)
    block = ExpandingBlock.from_word(chosen)
    endpoint = block.step(n)
    after = common_center_rank(words, endpoint)
    if after != before - block.length:
        raise AssertionError("common-center exact decrease failed")
    return {"word": chosen, "start": n, "endpoint": endpoint,
            "rank_before": before, "rank_after": after,
            "shortcut_steps": block.length}


def switch_guard(first_word: str, second_word: str, n: int) -> dict:
    """Audit a boundary AFTER maximal first collapse, BEFORE second starts."""
    if not is_prefix_free((first_word, second_word)):
        raise ValueError("this exact switch theorem requires a prefix-free pair")
    first, second = blocks((first_word, second_word))
    constant = coupling(first, second)
    if not constant:
        raise AssertionError("distinct prefix-free blocks cannot have the same center")
    c = signed_v2(constant)
    if c != common_prefix_length(first_word, second_word):
        raise AssertionError("valuation/parity-prefix identity failed")
    residual = valuation_two(first.defect(n))
    next_value = valuation_two(second.defect(n))
    if residual >= first.length:
        raise ValueError("the first block is still compatible; collapse was not maximal")
    if next_value < second.length:
        raise ValueError("the second block is not compatible")
    if residual != c:
        raise AssertionError("a prefix-free maximal switch must be resonant")
    odd_unit = first.defect(n) // (1 << c)
    cancellation = second.delta * odd_unit + constant // (1 << c)
    if cancellation == 0 or c + signed_v2(cancellation) != next_value:
        raise AssertionError("exact resonant cancellation formula failed")
    modulus = 1 << (second.length - c)
    residue = (-constant // (1 << c)) * pow(second.delta, -1, modulus) % modulus
    if odd_unit % modulus != residue:
        raise AssertionError("resonant unit guard failed")
    return {"first": first_word, "second": second_word, "boundary": n,
            "coupling": constant, "coupling_valuation": c,
            "first_residual_valuation": residual,
            "second_valuation": next_value,
            "odd_unit": odd_unit, "unit_modulus": modulus,
            "unit_residue": residue}


def reset_witness(first_word: str, second_word: str, desired_repeats: int) -> dict:
    """Construct P Q^t P: one maximal P phase resets Q to exactly t copies."""
    if type(desired_repeats) is not int or desired_repeats < 1:
        raise ValueError("desired_repeats must be positive")
    if not is_prefix_free((first_word, second_word)):
        raise ValueError("a prefix-free pair is required")
    blocks((first_word, second_word))
    prefix = first_word + second_word * desired_repeats + first_word
    affine = affine_word(prefix)
    # This positive lift avoids any terminal representative at 1.
    n = affine.residue + (1 << affine.steps)
    first = collapse(first_word, n)
    second = collapse(second_word, first.endpoint)
    if first.repeats != 1 or second.repeats != desired_repeats:
        raise AssertionError("the parity-prefix construction failed")
    guard = switch_guard(first_word, second_word, first.endpoint)
    return {"prefix": prefix, "start": n, "first": first.as_dict(),
            "second": second.as_dict(), "guard": guard,
            "repeat_vector_before": repeat_vector((first_word, second_word), n),
            "repeat_vector_after_first": repeat_vector((first_word, second_word), first.endpoint),
            "valuation_vector_before": exact_valuation_vector((first_word, second_word), n),
            "valuation_vector_after_first": exact_valuation_vector((first_word, second_word), first.endpoint)}


def collision_witness(words: tuple[str, ...], first_word: str,
                      second_word: str, start: int) -> dict:
    dictionary = blocks(words)
    if not is_prefix_free(words) or first_word == second_word:
        raise ValueError("a prefix-free dictionary and distinct chosen words are required")
    if first_word not in words or second_word not in words:
        raise ValueError("chosen words must belong to the dictionary")
    prefix = first_word + second_word + first_word + second_word
    affine = affine_word(prefix)
    if type(start) is not int or start < 2 or start % (1 << affine.steps) != affine.residue:
        raise ValueError("start must have the PQPQ parity prefix")
    first = collapse(first_word, start)
    second = collapse(second_word, first.endpoint)
    if first.repeats != 1 or second.repeats != 1:
        raise AssertionError("one-copy maximal phases were expected")
    values = [start, first.endpoint, second.endpoint]
    vectors = [exact_valuation_vector(words, n) for n in values]
    if vectors[0] != vectors[-1]:
        raise AssertionError("raw valuation vector did not return")
    return {"dictionary": words, "phase_words": [first_word, second_word],
            "states": values, "valuation_vectors": vectors,
            "repeat_vectors": [repeat_vector(words, n) for n in values],
            "bit_lengths": [n.bit_length() for n in values],
            "residues_mod_64": [n % 64 for n in values],
            "phases": [first.as_dict(), second.as_dict()],
            "guards": [switch_guard(first_word, second_word, first.endpoint),
                       switch_guard(second_word, first_word, second.endpoint)]}
