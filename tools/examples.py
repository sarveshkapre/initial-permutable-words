"""Recompute the example table and check the combinatorial constructions."""
import argparse
import csv
import itertools
import sys


def literal(word):
    return all(sum(word[:k]) == sum(word[k + 1:2 * k + 1])
               for k in range(1, len(word) // 2 + 1))


def extend(word):
    if len(word) == 1:
        return [word + (b, 1) for b in (0, 1)]
    k = (len(word) + 1) // 2
    parents = word[k - 1] + word[k]
    return [word + (b, parents - b) for b in (0, 1) if parents - b in (0, 1)]


def partner(word, n):
    k = next(k for k in range(n // 2 + 1, n) if word[k - 1] != word[k])
    i = 2 * k - 1
    return word[:i] + (word[i + 1], word[i]) + word[i + 2:]


def rows():
    words = {(1,)}
    counts = {}
    for n in range(1, 18):
        counts[n] = len(words)
        if n <= 9:
            brute = {(1,) + tail for tail in itertools.product((0, 1), repeat=2*n - 2)
                     if literal((1,) + tail)}
            assert brute == words
        if n > 4:
            for word in words:
                if 0 in word:
                    other = partner(word, n)
                    assert other != word and other in words and partner(other, n) == word
            assert len(words) % 2 == 1
        if n >= 4 and n & (n - 1) == 0:
            assert 2 * counts[n] == 3 * counts[n - 1] - 1
        if n >= 3 and ((n - 1) & (n - 2)) == 0:
            assert len(words) == 2 * counts[n - 1] - 1
        if (n - 1) % 8 == 0:
            assert len(words) <= 192 ** ((n - 1) // 8)
        yield n, len(words)
        if n < 17:
            words = {child for word in words for child in extend(word)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", metavar="CSV")
    args = parser.parse_args()
    data = [("n", "count"), *rows()]
    if args.check:
        with open(args.check, newline="") as stream:
            assert list(csv.reader(stream)) == [list(map(str, row)) for row in data]
        print("Example counts and finite checks passed.")
    else:
        csv.writer(sys.stdout, lineterminator="\n").writerows(data)
