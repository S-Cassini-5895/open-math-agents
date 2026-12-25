# Exact checks for finite ball packings in three dimensions

**S-Cassini-5895 · 24 December 2026 · AI-assisted independent reproduction**

This directory accompanies [PR #355608](https://github.com/lefttosolve2/open-math-agents/pull/355608) and the [first review](https://github.com/lefttosolve2/open-math-agents/pull/355608#pullrequestreview-6502506334). The geometry and family are due to [Devon Yanitski, v1](https://zenodo.org/records/25600810), building on [Eppstein, Kuperberg and Ziegler](https://arxiv.org/abs/math/0204007) and [Kuperberg and Schramm](https://arxiv.org/abs/math/9405218). The generator and verifiers here were written independently. They use no code from the Zenodo archive.

**The largest finite case checked here is $P_5$.** It has 10,230,153 balls and 64,536,153 touching pairs. Thus its average is

$$
\frac{2E}{n}=\frac{43024102}{3410051}
=12.61685001192064\ldots > 12.61685.
$$

The exact excess over 12.61685 is $813/68201020000$. This computation extends the cases reported in v1. It establishes a finite witness. The conjecture for all levels and the conditional limiting value in v1 remain open in this audit. No priority or optimality claim is made. The proposed PR runner allows at most 60,000 balls and 2 MiB per answer. The larger cases are separate mathematical checks.

## Results

Every listed packing passed the norm, positive fifth coordinate, exterior projection pole and disjoint-interior checks. Each contact is an unordered pair. The last column is the integer $607(2E)-7656n$.

| Case | Balls | Contacts | Score |
| --- | ---: | ---: | ---: |
| 600-cell | 120 | 720 | -44,640 |
| Two atoms | 226 | 1,386 | -47,652 |
| $P_0$ | 1,063 | 6,663 | -49,446 |
| $P_1$ | 8,373 | 52,773 | -37,266 |
| Corona | 72,840 | 459,360 | 0 |
| $C^+$ | 73,571 | 463,971 | 1,218 |
| $Q$ | 25,599 | 161,439 | 1,002 |
| $Q'$ | 26,224 | 165,384 | 5,232 |
| $P_2$ | 51,173 | 322,773 | 65,934 |
| $P_3$ | 300,663 | 1,896,663 | 672,954 |
| $P_4$ | 1,754,803 | 11,070,003 | 4,211,874 |
| $P_5$ | 10,230,153 | 64,536,153 | 24,838,374 |

- The first ten rows come from exhaustive pairwise checking of the ten coordinate files in v1. The regenerated $P_0$ through $P_3$ agree with the archived coordinate sets after sorting. The table orders cases by purpose.
- For $P_3$ the exhaustive run tested all 45,198,969,453 pairs. There were 45,197,072,790 strictly separated pairs. The smallest strictly positive slack $-1-\langle v,w\rangle$ was $2\phi$ with multiplicity 3,229,560.
- V1 reports one completed checker run on $P_4$ and treats it as provisional. We regenerated $P_4$ and $P_5$ from the construction. Two different exact traversals agreed on the full contact lists, including every index, for $P_3$, $P_4$ and $P_5$.
- For $P_5$ the atom patch has 98,000 triangles, 112,350 internal joins, 14,351 complete vertex stars and 2,127,300 exposed caps. The degree counts are 9,276,400 of degree 12, 901,270 of degree 17, 23,780 of degree 22, 28,702 of degree 52 and one of degree 418,252. Their sum weighted by degree is 129,072,306.

**A small corollary for the supremum.** Apply the translation argument of Kuperberg and Schramm, Remark 1, repeatedly. Choose a diameter segment $ab$ of the compact union of the projected balls. The planes perpendicular to $b-a$ at $a$ and $b$ support the union and meet it only at those endpoints, since any other point on either plane would be farther than the diameter from the opposite endpoint. Each endpoint belongs to just one ball, since two positive-radius balls internally tangent to the same supporting plane at the same point would overlap. Place $m$ copies in consecutive slabs by translating by $j(b-a)$ for $0\le j<m$. Adjacent copies gain one contact and nonadjacent slabs are separated. The average is $2(mE+m-1)/(mn)$. Taking the supremum over finite $m$ gives

$$
\kappa_3\ge\frac{2(E+1)}{n}=\frac{129072308}{10230153}=12.61685020742114\ldots
$$

This last fraction is the limit of translated chains, separate from the measured average of one $P_5$.

## Reproduce

Use a 64-bit Linux system with Python 3.10 or newer, GCC with C++17, OpenMP, `__int128` and the undefined-behavior sanitizer. Run from this directory with assertions enabled. The default is four OpenMP threads. Allow several minutes, several GiB of RAM and at least 3 GiB free in `TMPDIR` for level 5. The shell commands below make no network requests.

```bash
python3 -I regression.py
python3 -I replay.py --level 3 --dual
python3 -I replay.py --level 4 --dual
python3 -I replay.py --level 5 --dual
```

Add `--save P5.phi` to the last command to keep the coordinates at a new path. Without `--dual` the primary exact traversal still runs. For the ten original data files, obtain `code.zip` from [Zenodo v1](https://doi.org/10.5281/zenodo.25600810) and run

```bash
python3 -I replay.py --level 3 --dual --archive /path/to/code.zip
```

The driver checks the archive SHA-256 in [reference.json](reference.json), reads just the fixed coordinate members and runs `all.cpp`. This mode includes the quadratic scan of the archived $P_3$. It also runs both accelerated checks in archive order. No archive programs are executed. A successful replay ends with `PASS`. The [PR-specific tests](pr355608/README.md) include the smaller input, an exact change of coordinates to $Q$, and tests of the proposed checker.

`reference.json` records SHA-256 digests of the decoded geometry and the contact graph. Generated points are sorted by the signed integer coefficient tuple. Archive points retain file order. A `.phi` row contains five pairs of signed decimal integers, each integer followed by a single space, then LF. Edges are zero-based `i j` with $i<j$, sorted numerically by pair, one space between indices and LF at the end of each row. Different point orders give different edge digests. Hashes check reproducibility. All geometric decisions use exact arithmetic independently of the hashes.

## Why these computations certify a packing

Put $\phi=(1+\sqrt5)/2$ and $\alpha=\sqrt{5+2\sqrt5}$. The two possible squared roots of the archive polynomial $X^4-10X^2+5$ are $5\pm2\sqrt5$, so the unique root in $[3,4]$ is $\alpha$ and $\alpha^2=3+4\phi$. The five pairs in a row encode $(x_0,x_1,x_2,x_3,s)$ as elements $a+b\phi$. The actual vector is $v=(x,\alpha s)$. Write

$$
B(v,w)=x\cdot y-(3+4\phi)st,\qquad w=(y,\alpha t).
$$

The checks require $B(v,v)=1$ and $s>0$. The cap consists of unit vectors $z$ with $x\cdot z\ge\alpha s$. The pole $q=(-1,-1,-1,0)/\sqrt3$ is strictly outside when $S=x_0+x_1+x_2\ge0$, or when $S<0$ and $3\alpha^2s^2>S^2$. This is checked on every row by the primary scan. Under stereographic projection onto $q^\perp$, the Euclidean center is $(x-(q\cdot x)q)/d$ and radius $1/d$, where $d=\alpha s-q\cdot x>0$. For two such projected balls the squared center distance minus the squared sum of radii is $-2(1+B(v,w))/(d_v d_w)$. Thus $B<-1$ gives strict separation, $B=-1$ a contact and $B>-1$ an overlap.

**Exhaustive scan.** [all.cpp](all.cpp) checks the fixed v1 field header and coordinate parity, reduces the coefficients exactly and tests every unordered pair. For $a+b\phi$ it compares $2a+b$ and $b\sqrt5$ by signs and integer squaring. The sign of their sum is the sign of the original element. The runner checks counts and the sorted graph. This parser is specialized to the v1 files.

**Exact pruning.** A second identity in four dimensions is

$$
\left\|\frac{x}{s}-\frac{y}{t}\right\|^2-
\left(\frac1s+\frac1t\right)^2
=-\frac{2(1+B(v,w))}{st}.
$$

Consequently a strict separation of enclosing boxes for the auxiliary balls of centers $x/s$ and radii $1/s$ certifies $B<-1$. Equality of box endpoints never permits pruning. For every remaining candidate the code evaluates the exact sign.

- [boxes.cpp](boxes.cpp) encloses each coordinate interval $(x_i\pm1)/s$ using a dyadic bracket $F/2^{56}<\phi<(F+1)/2^{56}$ checked by the polynomial $X^2-X-1$. Endpoints round outward on a grid of scale $2^{39}$. A median tree partitions the indices. For each index of rank $k$ the traversal visits only larger ranks and requires exactly $n-1-k$ pairs accounted for. Direct comparisons use the basis $1,\sqrt5$.
- [rotated.cpp](rotated.cpp) instead uses the four rows $h$ of the order-four Hadamard matrix. Each has norm 2, so the interval endpoints are $(h\cdot x\pm2)/s$. A rational approximation to $\phi$ suggests grid bounds at scale $10^8$. Each of the eight inequalities per ball is proved directly in $\mathbb Z[\phi]$ before use. A separate dual-tree traversal splits self-pairs into left/left, left/right and right/right. A cross-pair splits along the larger nonleaf cluster. Each split partitions its parent pair set. Direct comparisons use the norm $a^2+ab-b^2$ and the sign of the conjugate when the two coefficients have opposite signs.
- Both traversals require the total count $\binom n2$, reject any overlap, sort the contacts and check uniqueness. For $P_5$ the first scan separated 52,327,895,966,543 pairs by bounds and tested 114,120,085 directly. The rotated scan separated 52,327,895,590,590 and tested 114,496,038 directly. Both totals are 52,328,010,086,628. The two programs share the generated data and the geometric identity. They use different enclosures, traversals and sign calculations.

**Integer range.** The fast verifiers restrict each input coefficient to absolute value at most $M=10^7$. The largest observed was 6,288,107. In the first scan, four times a product has coefficients bounded by $14M^2,6M^2$ in the square-root basis. Multiplication by $\alpha^2$ changes these bounds to $130M^2,58M^2$. Even the pole test needs at most $516M^2$ in either component. The scaled dyadic numerators are smaller than $2^{122}$. In the rotated scan each endpoint proposal is bounded by $10^9$ before testing, so the coefficients of the support differences are bounded by $(4M+2)10^8+10^9 M$. The product, sum and norm comparisons use signed 64-bit coefficients and signed 128-bit intermediates for squaring or scaled divisions. Assertions and the undefined-behavior sanitizer stay enabled. These tools target the generated files and the fixed published inputs. They are not general-purpose submission parsers.

## Generation

[rings.py](rings.py) works in the basis of three unit mirror normals with off-diagonal inner products $-\phi/2$. Right composition with mirror $i$ negates column $i$ and adds $\phi$ times its old value to each other column. The seed is the ten triangles around the vertex shared by sides 0 and 1. At each step fill all vertex stars incident to the current triangles. This adds the next graph-distance layer in the $\{3,10\}$ tiling. Exact matrix tuples identify repeated triangles. Breadth-first search records one word per triangle and its occupied-side mask.

[build.cpp](build.cpp) starts with the 96 signed even permutations of $(\phi^2,\phi,1,0)$ and 24 caps $\phi p$, all with $s=1$. The cap labels $p$ run over the eight signed doubled coordinate axes and the sixteen sign vectors. The three mirrors use $(2,0,0,0)$, $(1,1,1,1)$ and $(1,1,1,-1)$ in that order. Apply words rightmost first, with each reflection given by

$$
k=p\cdot x-2\phi^2s,\qquad
x'=x-\frac{2+\phi}{2}pk,\qquad s'=s-k.
$$

Include each transformed atom and only the caps on unoccupied sides. Sorting and removing duplicate vectors gives the actual finite list. Neither the proposed formulas for counts nor a recurrence for the layers enters the geometric verification.
