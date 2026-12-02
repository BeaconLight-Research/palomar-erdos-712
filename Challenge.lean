/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Drew Garman / BeaconLight Research.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The theorem statement `Erdos712.erdos_712.variants.limit_exists` and supporting
definitions `Finset.ContainsCompleteHypergraph`, `Hypergraph.extremalNumber`,
and `Hypergraph.cliqueExtremalNumber` are reproduced verbatim from
`google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/712.lean` and
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`, commit
`339eb89fa3ccad70e71e864ec31b33ec5810345e`, Apache-2.0). All other material
in this repository is licensed under the MIT License; see LICENSE.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Erdős Problem 712 — Existence of Hypergraph Turán Densities

This challenge module states the exact variant
`Erdos712.erdos_712.variants.limit_exists` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/712.lean`, commit
`339eb89fa3ccad70e71e864ec31b33ec5810345e`), using only Mathlib imports.

*References:*
- Erdős Problems, Problem 712, https://www.erdosproblems.com/712.
- G. Katona, T. Nemetz, and M. Simonovits, *On a problem of Turán in the theory of graphs*,
  Mat. Lapok **15** (1964), 228–238.
- P. Erdős, *On the combinatorial problems which I would most like to see solved*,
  Combinatorica **1** (1981), 25–42.
-/

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A copy of the complete `r`-uniform hypergraph on `k` vertices. -/
def ContainsCompleteHypergraph (H : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding a complete uniform hypergraph. -/
noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsCompleteHypergraph r k

end Hypergraph

namespace Erdos712

open Filter
open scoped Topology

/-- The normalized extremal numbers have a limit in $[0,1]$. This existence result does
not determine the value asked for in Erdős Problem 712. -/
theorem erdos_712.variants.limit_exists (r k : ℕ) :
    ∃ π ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
        atTop (𝓝 π) := by
  sorry

end Erdos712
