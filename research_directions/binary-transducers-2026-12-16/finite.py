"""Small deterministic finite automata. State names and symbols may be tuples."""


def build(start, symbols, step):
    """Breadth first reachability with a total transition table."""
    states = [start]
    seen = {start}
    table = {}
    for q in states:
        edges = tuple(step(q, a) for a in symbols)
        table[q] = edges
        for z in edges:
            if z not in seen:
                seen.add(z)
                states.append(z)
    return table


def quotient(table, label):
    """Stable refinement by final labels and successor classes."""
    colors = {q: label(q) for q in table}
    old_size = len(set(colors.values()))
    while True:
        groups = {}
        new = {}
        for q, edges in table.items():
            row = (colors[q], *(colors[t] for t in edges))
            new[q] = groups.setdefault(row, len(groups))
        if len(groups) == old_size:
            return old_size
        colors, old_size = new, len(groups)
