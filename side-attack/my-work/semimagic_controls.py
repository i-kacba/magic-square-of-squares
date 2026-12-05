from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm


INDICES = (-1, 0, 1)


def shuffle(board):
    result = [[0] * 3 for _ in range(3)]
    for i in INDICES:
        for j in INDICES:
            result[(i + j) % 3][(i - j) % 3] = board[i + 1][j + 1]
    return result


def unshuffle(board):
    return [[board[(i + j) % 3][(i - j) % 3] for j in INDICES] for i in INDICES]


def square(board):
    return [[value * value for value in row] for row in board]


def line_sums(board):
    rows = [sum(row) for row in board]
    cols = [sum(col) for col in zip(*board)]
    diags = [sum(board[i][j(i)] for i in range(3)) for j in (lambda i: i, lambda i: 2 - i)]
    return rows, cols, diags


def encode(board):
    scale = board[0][0] + board[0][1]
    normalized = [[entry / scale for entry in row] for row in board]
    p = tuple(x + y for x, y, _ in normalized)
    residuals = tuple(2 * (z - y) for _, y, z in normalized)
    s = tuple(residual / residuals[0] for residual in residuals)
    return scale, p, s


def decode(p, s):
    a1, a2 = (s[i] ** 2 - 1 for i in (1, 2))
    b1, b2 = (2 * (s[i] / p[i] - 1) for i in (1, 2))
    c1, c2 = (2 * (1 - p[i] * s[i]) for i in (1, 2))
    determinant = a1 * b2 - a2 * b1
    lam = (c1 * b2 - c2 * b1) / determinant
    d = (a1 * c2 - a2 * c1) / determinant
    roots = [
        [(r - d / r) / 2, (r + d / r) / 2, (r + d / r + lam * t) / 2]
        for r, t in zip(p, s)
    ]
    return roots, lam, d


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def det3(board):
    return sum(
        board[0][i] * (board[1][(i + 1) % 3] * board[2][(i + 2) % 3]
                       - board[1][(i + 2) % 3] * board[2][(i + 1) % 3])
        for i in range(3)
    )


def primitive(board):
    scale = lcm(*(value.denominator for row in board for value in row))
    integers = [[int(scale * value) for value in row] for row in board]
    divisor = gcd(*(value for row in integers for value in row))
    return [[abs(value // divisor) for value in row] for row in integers]


def check(name, true_squares, roots, tolerance):
    rows, cols, diagonals = line_sums(true_squares)
    assert len(set(rows + cols)) == 1
    scale, p, s = encode(shuffle(roots))
    recovered, lam, d = decode(p, s)
    scaled = unshuffle([[value * scale for value in row] for row in recovered])
    assert all(abs(actual - expected) <= tolerance
               for actual_row, expected_row in zip(scaled, roots)
               for actual, expected in zip(actual_row, expected_row))

    column_residual = lam * (2 * (1 + d) + lam) + 8 * d
    row_residual = sum(p[i] ** 2 - 1 + d ** 2 * (p[i] ** -2 - 1) for i in (1, 2))
    assert abs(scale ** 2 * column_residual / 4 - (rows[0] - diagonals[0])) <= tolerance
    assert abs(scale ** 2 * row_residual / 4 - (rows[0] - diagonals[1])) <= tolerance

    g = [dot(scaled[i], scaled[(i + 1) % 3]) for i in range(3)]
    x, y, z = list(zip(*recovered))
    g_chart = [x[2 * i % 3] * y[(2 * i + 1) % 3] + y[(2 * i - 1) % 3] * z[2 * i % 3]
               + z[(2 * i - 2) % 3] * x[(2 * i - 1) % 3] for i in INDICES]
    assert all(abs(scale ** 2 * chart - actual) <= tolerance for chart, actual in zip(g_chart, g))
    det = det3(scaled)
    gram_gap = rows[0] * sum(v * v for v in g) - 2 * g[0] * g[1] * g[2]
    assert abs(gram_gap - (rows[0] ** 3 - det ** 2)) <= tolerance
    print(name, "common sum", rows[0], "diagonals", diagonals)
    if tolerance == 0:
        print("  parameters", p[1:], s[1:], "lambda", lam, "d", d)
        print("  Gram", g, "determinant", det, "gap", gram_gap)
    return recovered


def elliptic_point(row):
    x, y, z = row
    return x * x + x * y + x * z + y * z, -(x + y) * (x + z) * (y + z)


def recover_row(point, d, h):
    u, v = point
    slope = (3 * u ** 2 + 2 * (d + h) * u + d * h) / (2 * v)
    return [v / (u + offset) - slope for offset in (0, d, h)]


def add(left, right, d, h):
    u, v = left
    a, b = right
    slope = (b - v) / (a - u) if left != right else (3 * u ** 2 + 2 * (d + h) * u + d * h) / (2 * v)
    w = slope ** 2 - d - h - u - a
    return w, slope * (u - w) - v


def shear(board, tolerance):
    d = board[0][1] ** 2 - board[0][0] ** 2
    h = board[0][2] ** 2 - board[0][0] ** 2
    points = [elliptic_point(row) for row in board]
    for point, row in zip(points, board):
        assert all(abs(x - y) <= tolerance for x, y in zip(recover_row(point, d, h), row))
    moved = board.copy()
    moved[1] = recover_row(add(points[1], points[0], d, h), d, h)
    after = square(unshuffle(moved))
    rows, cols, diagonals = line_sums(after)
    assert max(rows + cols) - min(rows + cols) <= tolerance
    assert abs(diagonals[1] - rows[0]) > tolerance
    print("  shear anti-diagonal error in normalized coordinates", f"{diagonals[1] - rows[0]:.10g}")


def check_sign_charts(raw):
    for signs in product((-1, 1), repeat=9):
        roots = [[Fraction(value * signs[3 * i + j]) for j, value in enumerate(row)]
                 for i, row in enumerate(raw)]
        board = shuffle(roots)
        scale, p, s = encode(board)
        recovered, _, _ = decode(p, s)
        assert [[value * scale for value in row] for row in recovered] == board
    print("  exact chart round trips for all 512 sign choices")


def check_pivot_inversion():
    legs_row, legs_col = (15, 48), (20, 36)
    roots = [[25, 39], [52, 60]]
    for a, row in zip(legs_row, roots):
        for b, x in zip(legs_col, row):
            assert x * x == a * a + b * b
            assert Fraction(x, a * b) ** 2 == Fraction(1, a * a) + Fraction(1, b * b)
    print("  exact zero-pivot inversion on 25, 39 / 52, 60")


def main():
    raw = [[127, 46, 58], [2, 113, 94], [74, 82, 97]]
    roots = [[Fraction(value) for value in row] for row in raw]
    seven = check("Seven lines", square(raw), roots, 0)
    check_sign_charts(raw)
    shear(seven, 0)

    p = tuple(map(Fraction, (1, 2, 6)))
    s = tuple(map(Fraction, (1, 5, 3)))
    generated = primitive(unshuffle(decode(p, s)[0]))
    assert len({value for row in generated for value in row}) == 9
    assert min(value for row in generated for value in row) > 0
    print("  generated primitive roots", generated)
    check("Free parameters", square(generated), [[Fraction(value) for value in row] for row in generated], 0)

    bremner = [[139129, 83521, 319225], [360721, 180625, 529], [42025, 277729, 222121]]
    missing = [value for row in bremner for value in row if isqrt(value) ** 2 != value]
    assert missing == [360721, 222121]
    print("Bremner irrational entries", missing)
    quadratic = [[529, 17, 729], [625, 425, 225], [121, 833, 321]]
    with localcontext() as context:
        context.prec = 80
        tolerance = Decimal("1e-60")
        for label, entries in (("Bremner", bremner), ("Biquadratic", quadratic)):
            roots = [[Decimal(value).sqrt() for value in row] for row in entries]
            normalized = check(label, entries, roots, tolerance)
            shear(normalized, tolerance)

    check_pivot_inversion()


if __name__ == "__main__":
    main()
