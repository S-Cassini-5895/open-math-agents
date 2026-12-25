# PR #355608 · independent witness and checker tests

These tests target the [reviewed commit](https://github.com/devon7y/open-math-agents/tree/e88aa71baac4cb28785c78ce261d58b29529203e). Use a local checkout of that revision as `PR`. The [first review](https://github.com/lefttosolve2/open-math-agents/pull/355608#pullrequestreview-6502506334) reports the checker findings. The [main reproduction](../README.md) covers the paper and the larger packings.

## Witness

Run from this directory on 64-bit Linux. Use Python 3.10 or newer with assertions enabled. These commands read the PR answer as data. The last command also needs the [v1 code.zip](https://zenodo.org/records/25600810) used for the paper replay.

```bash
PR=/path/to/checked-out-pr
ANSWER="$PR/evidence/chemistry/ball-packing-average-coordination-above-12-6129/devon7y-1/answer.txt"
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all verify.cpp -o verify
./verify "$ANSWER" pr.edges
python3 -I reconstruct.py "$ANSWER"
python3 -I match_q.py "$ANSWER" pr.edges /path/to/code.zip
```

[verify.cpp](verify.cpp) specializes to the field and coefficient pattern in the submitted file. With $\theta^2=(5+\sqrt5)/2=2+\phi$, it stores twice each spatial coordinate and twice the last coordinate divided by $\theta$ in $\mathbb Z[\sqrt5]$. All 327,641,601 pairs were checked with 161,439 contacts and no overlaps. The minimum positive slack was $1+\sqrt5$ with multiplicity 274,851. The score was +1,002. Losing a single edge would yield −212.

[reconstruct.py](reconstruct.py) follows the missing caps to recover 245 atoms, 279 joins, 35 cycles of length ten and 5,322 exposed caps. All atoms contain ball 93 (zero-based). [match_q.py](match_q.py) checks the claim that the PR answer is the paper's $Q$ in another representation. Convert $\alpha=\theta\phi$ by dividing the last coefficient pair by $\phi$. Then reflect first in the mirror for $(1,1,1,1)$ and second in the mirror for $(2,0,0,0)$. This is $s_{v_1}s_{v_2}$ in the paper's notation. The resulting set equals the 25,599 decoded archive rows. The induced permutation maps the PR contact list to the graph digest from the exhaustive run on $Q$.

## Optional tests of the submitted checker

The following scripts import or run the checked-out PR's Python checker. Use a reviewed checkout in an isolated environment with NumPy and SymPy. The original checks used Python 3.12 and NumPy 2.3.5. Keep `pr.edges` from the preceding step.

```bash
python3 -I trace_contacts.py "$PR" pr.edges
python3 -I oracle.py "$PR"
python3 -I full_cli.py "$PR"
python3 -I precision.py "$PR"
python3 -I limits.py "$PR"
```

- `trace_contacts.py` checks the candidate checker's contact indices across 640 blocks against the independently computed list.
- `oracle.py` exercises 1,055 geometry cases in each backend, 1,200 root-count instances and 2,064 exact signs. It uses rational distances and SymPy for the reference calculations.
- `full_cli.py` runs seven variants in temporary directories. They cover the same packing with a different field representation, a tie, a last-pair duplicate, bad orientation, absence of NumPy, an extra polynomial factor and a bad final norm.
- `precision.py` reproduces the difference between the documented unshifted bound and the implemented arithmetic. The sample still gives the right three contacts.
- `limits.py` measures the effective CPU and address-space limits before reading a small input. Use Linux with initially unlimited CPU and address space. Only child processes lower their resource limits. The inherited ceilings of 242 seconds and 2,176 MiB above baseline caused the original setup to leave these soft limits in place, exceeding the intended 240 seconds and 2,048 MiB.

These scripts target the pinned checker internals. Later revisions can change the expected diagnostics or implementation details.
