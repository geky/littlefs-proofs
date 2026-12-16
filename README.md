## littlefs-proofs

Interesting proofs relevant to [littlefs][littlefs]. Formally verified
in [Lean][lean] as much as possible.

```
\          /
 \        /  .---._____
  \------/  |          |
   \    /   | littlefs |
    \  /    |          |  .
     \/     '----------'  /
```

## Verifying

To verify a Lean proof, you build it, and, if there are no warnings or
errors, the proof is correct. Well, assuming no bugs in Lean itself.

The Lean toolchain can be found [here][lean-toolchain]. They recommend
VS Code, but I just used Vim and things worked well enough. Vim digraphs
(`:help digraphs`) make input of Unicode math/Greek characters
relatively easy (which Lean makes heavy use of).

I'd also recommend pinning the current Lean version. Otherwise seemingly
innocuous commands such as `lake --help` try to download and update the
entire toolchain, which is not exactly helpful
([leanprover/elan#198][elan-198]).

``` bash
$ elan show
leanprover/lean4:v4.36.0 (default)
...
$ elan default leanprover/lean4:v4.36.0
```

---

To build:

``` bash
lake build
```

To watch build (useful when working on a proof):

``` bash
while true ; do inotifywait -rqe modify . ; lake build ; done
```

The Lean toolchain also generates a GitHub action, which is nice. If you
see a green checkmark above, that means `lake build` is passing without
warnings.

---

Heavy use of [`trace_state`][tactic-trace-state] is useful for building
an understanding of the current goal state:

``` lean4
-- proof any linear τ(x) trivializes
theorem linear_trivial
    (τ : CrcField w -> CrcField w)
    [τ_linear : Fact (IsLinearMap (CrcField w) τ)]
  ---------------------------------------
  : ∀ g Δc : CrcField w, Δδ τ g Δc = τ Δc
  ---------------------------------------
  := by
    intro g Δc
    -- expand delta
    unfold Δδ
    trace_state
    sorry
```

``` bash
$ lake build
info: gcksum_cube_optimal.lean:89:4: w : ℕ
w_nezero : NeZero w
w_word_sized : Fact (∃ (n : ℕ), w = 2 ^ n - 1)
τ : CrcField w → CrcField w
τ_linear : Fact (IsLinearMap (CrcField w) τ)
g Δc : CrcField w
⊢ τ (g + Δc) - τ g = τ Δc
warning: gcksum_cube_optimal.lean:79:8: declaration uses `sorry`
```

In this small example, the current goal is the expression after the "⊢"
symbol. We're trying to show $`\tau(g + \Delta c) - \tau(g)`$ is equal
to $`\tau(\Delta c)`$ (the $`g`$ drops out), and the constraint
`τ_linear` will probably prove useful. Lean also warns the proof is
incomplete due to the use of `sorry`.

If you're curious, [`linear_trivial`](./gcksum_cube_optimal.lean?raw=1#:~:text=theorem%20linear_trivial) contains the completed proof.

You can also just leave the proof incomplete and Lean will dump the
current goal with an error, but I like to terminate incomplete proofs
with `trace_state ; sorry` so incompleteness is a warning and
unintentional mistakes jump out as errors.

## Interesting results

Hopefully this list will grow:

- [$`\tau(x)=x^3`$ is optimal for $`\tau g(x)`$ in $`\mathrm{GF}(2^{2^n-1})`$ ](#tauxx3-is-optimal-for-tau-gx-in-mathrmgf22n-1)
- [$`\tau(x)=x^3`$ is optimal for $`\Delta \delta(x)`$ in $`\mathrm{GF}(2^{2^n-1})`$ ](#tauxx3-is-optimal-for-delta-deltax-in-mathrmgf22n-1)

### Global-checksums (gcksums) in CRC rings

Original commit: [littlefs-project/littlefs@1c5adf7][littlefs-1c5adf7]

First, some context.

In littlefs, metadata is stored in an unordered set of metadata logs,
referred to as "mdirs". Each mdir can be updated atomically without
affecting the other mdirs. This allows for cheap metadata updates and
sidesteps the wandering tree problem ([ref][wandering-tree]), but
creates several new problems.

The one we're interested in here is trying to store a single
filesystem-wide checksum. Traditionally this is done with a
Merkle-esque-tree construction, where each CoW pointer includes a
checksum of its children, but relying on pointer-embedded checksums
would break the independence of mdir updates.

Our solution is to store a _global checksum (gcksum)_ in
_global-state (gstate)_, where gstate is distributed across the mdirs as
a set of xorable _gdeltas_:

```
mdirs
.---.---.  .---.---.  .---.---.  .---.---.
|δ0=1234|  |       |  |δ2=482b|  |δ3=9ae1|
|     | |  |       |  |     | |  |     | |
'---'-|-'  '---'---'  '---'-|-'  '---'-|-'
      |                     v          v
      '------------------> xor -----> xor --> gstate=c0fe
```

``` math
g = \sum{\delta_i}
```

Humorously though, if we do this naively, things fall apart. Say we just
xor all the mdir checksums together and shove that in gstate:

```
mdirs
.---.---.  .---.---.  .---.---.  .---.---.
|data+δ0|  |data+δ1|  |data+δ2|  |data+δ3|
|     | |  |     | |  |     | |  |     | |
'---'-|-'  '---'-|-'  '---'-|-'  '---'-|-'
'-.---|-'  '-.---|-'  '-.---|-'  '-.---|-'
cksum |    cksum |    cksum |    cksum |
  |   |      v   |      v   |      v   |
  '---|---> xor -|---> xor -|---> xor -|----> gcksum
      |          v          v          v        ?=
      '-------> xor -----> xor -----> xor --> gcksum
```

``` math
g = \sum{c_i} = \sum{\delta_i}
```

When we update an mdir, we xor the mdir's gdelta with the xor of the new
gcksum, $`\Delta g = g' - g`$:

``` math
\begin{aligned}
\Delta \delta_i = \Delta g &= g' - g \\
    &= (g + \Delta c_i) - g \\
    &= \Delta c_i
\end{aligned}
```

But, uh oh, $g$ just canceled itself out! In effect we've just appended
the checksum twice (formalized as [`noop_trivial`][noop_trivial]).

To solve this, we apply a non-linear function $`\tau(x)`$, that mixes in
bits from the other mdir checksums:

```
mdirs
.---.---.  .---.---.  .---.---.  .---.---.
|data+δ0|  |data+δ1|  |data+δ2|  |data+δ3|
|     | |  |     | |  |     | |  |     | |
'---'-|-'  '---'-|-'  '---'-|-'  '---'-|-'
'-.---|-'  '-.---|-'  '-.---|-'  '-.---|-'
cksum |    cksum |    cksum |    cksum |
  |   |      v   |      v   |      v   |
  '---|---> xor -|---> xor -|---> xor -|----> gcksum
      |          |          |          |   .--τ--'
      |          |          |          |   '-> τ(gcksum)
      |          v          v          v          ?=
      '-------> xor -----> xor -----> xor ---> τ(gcksum)
```

``` math
\tau(g) = \tau{\left(\sum{c_i}\right)} = \sum{\delta_i}
```

In littlefs, we use $`\tau(x)=x^3`$ in a CRC ring, where:

``` math
a \cdot b \mapsto \mathrm{crc32c}((a \otimes b) \gg w) \oplus (a \otimes b)
```

Due to modern CRC construction preferring polynomials of the form
$`P(x)=Q(x)\cdot(x+1)`$ where $`Q(x)`$ is irreducible, this maps
word-sized CRCs $w=2^n$, to a 1-bit smaller Galois field,
$`\mathrm{GF}(2^{2^n-1})`$.

### $`\tau(x)=x^3`$ is optimal for $`\tau g(x)`$ in $`\mathrm{GF}(2^{2^n-1})`$

Where $`\tau g(x)`$ is just $`\tau(x)`$ itself:

``` math
\tau g(x) = \tau(x)
```

This is formalized in Lean like so:

``` lean4
-- proof cube is optimal for τg(x) in GF(2^(2^n-1))
theorem cube_τg_optimal
  -------------------------------------------------------
  : ∀ τ : CrcField w -> CrcField w,
    #({y | ∃ x, τg τ x = y} : Finset (CrcField w))
      ≤ #({y | ∃ x, τg cube x = y} : Finset (CrcField w))
  -------------------------------------------------------
```

This is saying that for all possible $`\tau(x)`$ functions, the number
of solutions to $`\tau(x)`$ is less than or equal to the number of
solutions to $`x^3`$.

There is actually a hidden assumption here, that the number of solutions
is equivalent to optimality. But I think this is a reasonable approach.
The idea is a $`1{\rightarrow}1`$ mapping preserves all information, so
the closer we can get to that the better.

---

The proof is in [`cube_τg_optimal`][cube_τg_optimal], and follows these
rough steps:

1. $x^e$ is optimal iff $e$ is coprime with the order of the field's
   multiplicative cycle
   ([`pow_optimal_iff_coprime_mul`][pow_optimal_iff_coprime_mul]).

2. The order of $`\mathrm{GF}(2^{2^n-1})^{\times} = 2^{2^n-1}-1`$.

3. Which can be rewritten as
   $`2^{2^n-1}-1 = \underbrace{(2^{2^n}-1)}_a - \underbrace{(2^{2^n-1})}_b`$,
   where $a$ is a product of Fermat numbers ([A051179][A051179])
   and $b$ is a power-of-two ([A000079][A000079]).

4. 3 divides the products of Fermat numbers, so divides $a$.

5. 3 is notably not 2, so coprime with $b$.

6. So 3 is coprime with $`\mathrm{GF}(2^{2^n-1})^{\times}`$
   ([`coprime_dvd_sub_of_coprime`][coprime_dvd_sub_of_coprime]).

### $`\tau(x)=x^3`$ is optimal for $`\Delta \delta(x)`$ in $`\mathrm{GF}(2^{2^n-1})`$

Where:

``` math
\Delta \delta(x) = \tau(x + \Delta c) - \tau(x)
```

This is formalized in Lean like so:

``` lean4
-- proof cube is optimal for Δδ(x) in GF(2^(2^n-1))
theorem cube_Δδ_optimal (Δc : CrcField w)
  ----------------------------------------------------------
  : ∀ τ : CrcField w -> CrcField w,
    #({y | ∃ x, Δδ τ x Δc = y} : Finset (CrcField w))
      ≤ #({y | ∃ x, Δδ cube x Δc = y} : Finset (CrcField w))
  ----------------------------------------------------------
```

This is saying that for all possible $`\tau(x)`$ functions, the number
of solutions to $`\Delta \delta(x)`$ with $`\tau(x)`$ is less than or
equal to the number of solutions to
$`\Delta \delta(x)`$ with $`\tau(x)=x^3`$.

---

The proof is in [`cube_Δδ_optimal`][cube_Δδ_optimal], and follows these
rough steps:

1. First note that given $x_1$, $x_2$ such that $`x_2=x_1+\Delta c`$
   gives you the same $y$. This is true for any $`\tau(x)`$, and limits
   the number of solutions to at most $`\frac{2^w}{2}`$
   ([`any_τ_Δδ_le_half_univ`][any_τ_Δδ_le_half_univ]).

2. Expanding $`\Delta \delta(x)`$ with $`\tau(x)=x^3`$ gives us a
   2-degree polynomial:
   $`\Delta \delta(x) = x^2\Delta c + x(\Delta c)^2 + (\Delta c)^3`$,
   implying at most 2 roots, aka at most 2 collisions, limiting the
   number of solutions to at least $`\frac{2^w}{2}`$
   ([`cube_Δδ_ge_half_univ`][cube_Δδ_ge_half_univ]).

3. Min = max, therefore $`\tau(x)=x^3`$ is optimal.


## Open problems

If anyone is interested in a challenge, there are several additional
proofs I would like to formalize, but are currently low-priority for me.

### CTZ skip-lists

The math behind littlefs v2's CTZ skip-lists would be great to formalize
([ref][littlefs-ctz-skip-lists]).

In particular, these equations:

1. The number of pointers converges to 2 per block (CTZ builds a perfect
   binary tree):

   <div align="center">

   $`\displaystyle
   \lim_{n\to\infty}\frac{1}{n}\sum_i^{n}\left(\mathrm{ctz}(i)+1\right)
      = \sum_i\frac{1}{2^i} = 2
   `$

   </div>

2. The file size $N$ of a CTZ skip-list with $n$ blocks, which block
   size $B$ in bytes and word size $w$ in bits:

   <div align="center">

   $`\displaystyle
   N = \sum_i^n\left(B-\frac{w}{8}\left(\mathrm{ctz}(i)+1\right)\right)
     = Bn - \frac{w}{8}\left(2n-\mathrm{popcount}(n)\right)
   `$

   </div>

   This property was invaluable in the informal proof
   ([A001511][A001511] + [A005187][A005187], OEIS is awesome):
   
   <div align="center">

   $`\displaystyle
   \sum_i^n\left(\mathrm{ctz}(i)+1\right) = 2n-\mathrm{popcount}(n)
   `$

   </div>
   
   But may also need to be formalized as a lemma.

3. The inverse mapping of file offset $N$ to block index $n$ + offset
   $`\mathit{off}`$:

   <div align="center">

   $`\displaystyle
   \begin{gathered}
   N = Bn - \frac{w}{8}\left(2n-\mathrm{popcount}(n)\right)
       + \mathit{off} \\
     \implies \\
     n = \left\lfloor
         \frac{N-\frac{w}{8}\left(\mathrm{popcount}
            \left(\frac{N}{B-2\frac{w}{8}}-1\right)+2\right)}
         {B-2\frac{w}{8}}\right\rfloor \\
     \land \\
     \mathit{off}
        = N
          - \left(B-2\frac{w}{8}\right)n
          - \frac{w}{8}\mathrm{popcount}(n)
   \end{gathered}
   `$

   </div>

   This one's a doozy. But very valuable.
   
   Also maybe showing these don't overflow? That was a bug at one point.

### Global-checksums (gcksums) in word-sized fields

The above proofs are for CRC rings, but it would also be interesting to
find an optimal $`\tau(x)`$ for word-sized Galois fields,
$`\mathrm{GF}(2^{2^n})`$. This would be more useful for non-CRC things
like cryptographic hashes.

Humorously, [`cube_τg_optimal`][cube_τg_optimal] actually proves
$`\tau(x)=x^3`$ is suboptimal (TODO wait we can formalize this too). So
far brute force suggests $`\tau(x)=x^{-1}`$ is optimal in
$`\mathrm{GF}(2^4)`$, $`\mathrm{GF}(2^8)`$, and $`\mathrm{GF}(2^{16})`$,
but things related to Fermat numbers are notorious for not exactly
extrapolating ([ref][fermat-primes]).

The two branches of this are:

1. It would be valuable to prove $`\tau(x)=x^{-1}`$ is/isn't optimal for
   both:

   1. $`\tau g(x) = \tau(x)`$
   2. $`\Delta \delta(x) = \tau(x + \Delta c) - \tau(x)`$

2. It would also be valuable to find the bounds of $`\tau(x) = x^7`$ for
   both:

   1. $`\tau g(x) = \tau(x)`$
   2. $`\Delta \delta(x) = \tau(x + \Delta c) - \tau(x)`$

   $`\tau(x)=x^{-1}`$ is comically the worst-case number of
   multiplications, $`{\sim}2w`$ even with binary exponentiation, and
   $`x^7`$ may be a reasonable compromise with only $`{\sim}6`$
   if $`x^{-1}`$ is too slow. 7 is coprime with the products of Fermat
   numbers, so it's at least optimal $`\tau g(x)`$. And
   $`\Delta \delta(x)`$ expands to a 6-degree polynomial, which is not
   too shabby.

I'm currently calling these permute functions the hepteract function
$`\tau(x)=x^7`$, and antimoneract function $`\tau(x)=x^{-1}`$, as a
joke.

[![Graph representation of a hepteract][hepteract.svg]][hypercube]

Be not afraid! ([ref][hypercube])

## Additional resources

This project was in part an effort to build confidence in some of the
trickier math problems in littlefs, and in part to learn about Lean and
interactive theorem proving.

During this journey, these resources proved (heh) very useful:

- [Theorem Proving in Lean 4][lean-tpil4]
- [A Beginner's Companion to Theorem Proving in Lean 4][lean-tpil4-companion]
- [Is This the End of Handwritten Math? Introducing Lean (Video)][lean-is-this-the-end]
- [Mathlib 4 Documentation][lean-mathlib-docs]
- [Loogle][lean-loogle]


[littlefs]: https://github.com/littlefs-project/littlefs
[littlefs-ctz-skip-lists]: https://github.com/littlefs-project/littlefs/blob/master/DESIGN.md#ctz-skip-lists
[littlefs-1c5adf7]: https://github.com/littlefs-project/littlefs/commit/1c5adf71b38f8eb26e5a00798bfdb5eac6c20a74

[lean]: https://lean-lang.org
[lean-toolchain]: https://lean-lang.org/install/manual
[tactic-trace-state]: https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/#trace_state
[lean-tpil4]: https://lean-lang.org/theorem_proving_in_lean4
[lean-tpil4-companion]: https://emallson.net/blog/a-beginners-companion-to-theorem-proving-in-lean
[lean-is-this-the-end]: https://www.youtube.com/watch?v=0QZI_m8WZ0Q
[lean-mathlib-docs]: https://leanprover-community.github.io/mathlib4_docs
[lean-loogle]: https://loogle.lean-lang.org

[elan-198]: https://github.com/leanprover/elan/issues/198

[A051179]: https://oeis.org/A051179
[A000079]: https://oeis.org/A000079
[A001511]: https://oeis.org/A001511
[A005187]: https://oeis.org/A005187

[fermat-primes]: https://en.wikipedia.org/wiki/Fermat_number#Primality
[wandering-tree]: http://www.linux-mtd.infradead.org/tech/JFFS3design.pdf
[hepteract.svg]: https://upload.wikimedia.org/wikipedia/commons/2/2d/7-cube_graph.svg
[hypercube]: https://en.wikipedia.org/wiki/Hypercube

[noop_trivial]: ./gcksum_cube_optimal.lean?raw=1#:~:text=theorem%20noop_trivial
[linear_trivial]: ./gcksum_cube_optimal.lean?raw=1#:~:text=theorem%20linear_trivial
[cube_τg_optimal]: ./gcksum_cube_optimal.lean?raw=1#:~:text=theorem%20cube_τg_optimal
[cube_Δδ_optimal]: ./gcksum_cube_optimal.lean?raw=1#:~:text=theorem%20cube_Δδ_optimal
[pow_optimal_iff_coprime_mul]: ./gcksum_cube_optimal.lean?raw=1#:~:text=lemma%20pow_optimal_iff_coprime_mul
[coprime_dvd_sub_of_coprime]: ./gcksum_cube_optimal.lean?raw=1#:~:text=lemma%20coprime_dvd_sub_of_coprime
[any_τ_Δδ_le_half_univ]: ./gcksum_cube_optimal.lean?raw=1#:~:text=lemma%20any_τ_Δδ_le_half_univ
[cube_Δδ_ge_half_univ]: ./gcksum_cube_optimal.lean?raw=1#:~:text=lemma%20cube_Δδ_ge_half_univ

