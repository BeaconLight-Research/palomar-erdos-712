# Erdős Problem 712: Existence of Hypergraph Turán Densities

Machine-checked Lean 4 / Mathlib formalization of the Katona–Nemetz–Simonovits theorem establishing the existence of hypergraph Turán densities for [Erdős Problem 712](https://www.erdosproblems.com/712), structured for verification by the [Palomar Registry](https://palomar-registry.org).

## Theorem Formalized

The statement matches `FormalConjectures/ErdosProblems/712.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjectures/ErdosProblems/712.lean) (pinned commit `339eb89fa3ccad70e71e864ec31b33ec5810345e`) verbatim, using only Mathlib imports:

- **`Erdos712.erdos_712.variants.limit_exists`**:
  For every $r, k \in \mathbb{N}$, there exists $\pi \in [0, 1]$ such that
  $$\lim_{n \to \infty} \frac{\mathrm{ex}_r(n, K_k^r)}{\binom{n}{r}} = \pi,$$
  where $\mathrm{ex}_r(n, K_k^r)$ is `Hypergraph.cliqueExtremalNumber n r k`, the maximum number of $r$-edges on $n$ vertices with no $k$-vertex subset containing all $\binom{k}{r}$ of its $r$-subsets.

### Proof Overview

1. **Normalization bounds**: Every admissible $r$-uniform family on $\mathrm{Fin}\, n$ is a subset of all $r$-element subsets of $\mathrm{Fin}\, n$, so $\mathrm{ex}_r(n, K_k^r) \le \binom{n}{r}$, placing the normalized density in $[0, 1]$ whenever $n \ge r$.
2. **Degenerate case ($r = 0$)**: For every $n \ge k$, there is a $k$-element subset $S \subseteq \mathrm{Fin}\, n$, and $\binom{S}{0} = \{\emptyset\}$. Hence no admissible $0$-uniform family can contain $\emptyset$, giving $\mathrm{ex}_0(n, K_k^0) = 0$ for all $n \ge k$ and convergence to $\pi = 0 \in [0, 1]$.
3. **Vertex-deletion double counting ($r \ge 1$)**: For any $K_k^r$-free $r$-uniform hypergraph $H$ on $\mathrm{Fin}(n+1)$ and any vertex $v$, pulling back $\{e \in H : v \notin e\}$ along `v.succAboveEmb` yields a $K_k^r$-free $r$-uniform hypergraph on $\mathrm{Fin}\, n$, so $|\{e \in H : v \notin e\}| \le \mathrm{ex}_r(n, K_k^r)$. Double-counting non-incident pairs $(e, v)$ gives
   $$(n + 1 - r) \cdot \mathrm{ex}_r(n + 1, K_k^r) \le (n + 1) \cdot \mathrm{ex}_r(n, K_k^r).$$
4. **Monotonicity and convergence**: Combining the double-counting inequality with the binomial identity $(n + 1 - r)\binom{n+1}{r} = (n + 1)\binom{n}{r}$ for $n \ge r$ shows that $a_m = \mathrm{ex}_r(m + r, K_k^r) / \binom{m + r}{r}$ is antitone and bounded in $[0, 1]$. By monotone convergence (`tendsto_atTop_ciInf`), the sequence converges to $\pi = \inf_m a_m \in [0, 1]$.

## Repository Layout

- `Challenge.lean` — Minimal Mathlib-only statement surface (with `sorry` placeholder).
- `Erdos712.lean` — Complete proof of `Erdos712.erdos_712.variants.limit_exists`.
- `Solution.lean` — Thin re-export of `Erdos712` for Palomar Comparator verification.
- `comparator.json` — Palomar Comparator configuration targeting `Erdos712.erdos_712.variants.limit_exists` under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` — `formalization.yaml` v0.4 metadata.

## Building

```bash
lake exe cache get
lake --wfail build Erdos712
lake --wfail build Solution
lake build Challenge
```

## License

MIT License (see [LICENSE](LICENSE)). The verbatim upstream theorem statement `Erdos712.erdos_712.variants.limit_exists` and supporting definitions `Finset.ContainsCompleteHypergraph`, `Hypergraph.extremalNumber`, and `Hypergraph.cliqueExtremalNumber` originate from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/712.lean` and `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`, commit `339eb89fa3ccad70e71e864ec31b33ec5810345e`, Apache-2.0).
