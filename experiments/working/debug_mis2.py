"""Find the smallest failing random graph and trace the B&B against brute force."""

import random
import sys

sys.path.insert(0, ".")
from exact_indep import max_independent_set_size  # noqa: E402


def brute(adj, n):
    best = 0
    for mask in range(1 << n):
        if mask.bit_count() <= best:
            continue
        ok = True
        m = mask
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if adj[v] & m:
                ok = False
                break
        if ok:
            best = mask.bit_count()
    return best


def main():
    random.seed(7)
    smallest = None
    for trial in range(20000):
        n = random.randint(1, 8)
        p = random.choice([0.2, 0.4, 0.6, 0.8])
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if random.random() < p:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        a = max_independent_set_size(adj, n)
        b = brute(adj, n)
        if a != b:
            print(f"MISMATCH n={n} bb={a} brute={b}")
            print("adj =", adj)
            break
    else:
        print("no mismatch in random tests")


if __name__ == "__main__":
    main()
