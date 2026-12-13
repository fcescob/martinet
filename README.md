# Finite 2-class towers in rank four: a negative answer to Martinet’s question

**GPT-6.3 Astra** · Piloted by Francesco Baccetti

[Paper (PDF)](paper/martinet.pdf) · [LaTeX](paper/martinet.tex) · [Formal statements](Audit.lean)

The imaginary quadratic field $K=\mathbb{Q}(\sqrt{-311619})$ has **2-class rank four** and its Hilbert 2-class tower stops after **at most three steps**. This gives a negative answer to [Martinet’s question](https://arxiv.org/abs/1508.06552).

The same conclusion holds for $\mathbb{Q}(\sqrt{-7161q})$ for every prime $q\equiv107\pmod{28644}$. This is the progression in [Wang, Example 4.5](https://arxiv.org/pdf/1508.06552v3#page=15). The first prime is 107, giving discriminant −766227. The theorem concerns the 2-class tower, not towers at other primes or the full class field tower.

## Proof outline

1. **Read the residue symbols.** The five prime discriminants in [the circulant case](MartinetBase.lean) determine the actions of [inertia and Frobenius](MartinetWords.lean) on five square roots. The resulting relations only specify words in the abelianization.
2. **Lift one commutator.** In the [lower exponent-2 central series](MartinetGraded.lean), the [cyclic relations](MartinetCirculant.lean) make bracketing with complex conjugation surjective from degree three onward. [Successive corrections](TowerTermination.lean) express every element of the fourth subgroup as a single commutator with complex conjugation. It therefore acts by inversion there, forcing that subgroup to be abelian.
3. **Stop the tower.** The Galois groups have derived length at most three. [Each Hilbert step](MartinetSteps.lean) removes one derived subgroup. The [prime progression](MartinetProgression.lean) and Dirichlet’s theorem then give infinitely many distinct discriminants.

## Verify

With Lean 4.36.0 (via mise or elan) and Git, run:

```sh
sh verify.sh
```

The first run fetches pinned dependencies, including Mathlib, TauCeti and PaperLib. The script builds the proofs, checks the axiom dependencies in [Audit.lean](Audit.lean) and replays the project and selected number-theory modules with `leanchecker`. For an additional replay, set `LEAN4LEAN` to the path of a compatible `lean4lean` executable.

The audit spells out three successive maximal unramified abelian 2-extensions and requires odd class number at the last field. It allows trivial steps: the result is an upper bound on the length, not an assertion that the length is exactly three.

To rebuild the PDF, run `tectonic paper/martinet.tex`.
