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

public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Existence of hypergraph Turán densities

The vertex-deletion argument of Katona, Nemetz, and Simonovits bounds each
normalized extremal number by the preceding one.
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

open Finset Hypergraph

private theorem extremal_le_choose (n r k : ℕ) : cliqueExtremalNumber n r k ≤ n.choose r := by
  unfold cliqueExtremalNumber extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter, mem_powerset] at hH
  simpa using card_le_card hH.1

private theorem density_mem_Icc {n r : ℕ} (k : ℕ) (hr : r ≤ n) :
    (cliqueExtremalNumber n r k : ℝ) / n.choose r ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  apply (div_le_one (by exact_mod_cast Nat.choose_pos hr)).2
  exact_mod_cast extremal_le_choose n r k

private theorem extremal_zero {n k : ℕ} (hk : k ≤ n) : cliqueExtremalNumber n 0 k = 0 := by
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hk)
  apply Nat.eq_zero_of_le_zero
  unfold cliqueExtremalNumber extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter, mem_powerset] at hH
  obtain ⟨hsub, hfree⟩ := hH
  apply le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have hempty : e = ∅ := by simpa using hsub he
  subst e
  exact hfree ⟨S, hS, by simpa [powersetCard_zero] using he⟩

private theorem deletion_card_le {n r k : ℕ} {H : Finset (Finset (Fin (n + 1)))}
    (hH : H ⊆ univ.powersetCard r) (hfree : ¬ H.ContainsCompleteHypergraph r k)
    (v : Fin (n + 1)) : (H.filter (fun e ↦ v ∉ e)).card ≤ cliqueExtremalNumber n r k := by
  classical
  let D := H.filter (fun e ↦ v ∉ e)
  let f := v.succAboveEmb
  have hD : D ⊆ (univ.powersetCard r).map (mapEmbedding f).toEmbedding := by
    rw [← powersetCard_map]
    intro e he
    obtain ⟨heH, hve⟩ := mem_filter.mp he
    refine mem_powersetCard.mpr ⟨?_, (mem_powersetCard.mp (hH heH)).2⟩
    intro x hx
    have hne : x ≠ v := fun h ↦ hve (h ▸ hx)
    have hxrange : x ∈ Set.range v.succAbove := by simpa using hne
    obtain ⟨y, hy⟩ := hxrange
    exact mem_map.mpr ⟨y, mem_univ _, hy⟩
  obtain ⟨G, hG, hmap⟩ := subset_map_iff.mp hD
  have hGfree : ¬ G.ContainsCompleteHypergraph r k := by
    rintro ⟨S, hS, hclique⟩
    apply hfree
    refine ⟨S.map f, by simpa using hS, ?_⟩
    rw [powersetCard_map]
    have hGH : G.map (mapEmbedding f).toEmbedding ⊆ H := hmap ▸ (filter_subset _ H : D ⊆ H)
    exact (map_subset_map.mpr hclique).trans hGH
  change D.card ≤ _
  rw [hmap, card_map]
  unfold cliqueExtremalNumber extremalNumber
  apply Finset.le_sup (f := card)
  simpa only [mem_filter, mem_powerset] using And.intro hG hGfree

private theorem deletion_bound (n r k : ℕ) :
    (n + 1 - r) * cliqueExtremalNumber (n + 1) r k ≤ (n + 1) * cliqueExtremalNumber n r k := by
  classical
  conv_lhs => unfold cliqueExtremalNumber extremalNumber
  rw [Finset.mul_sup₀]
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter, mem_powerset] at hH
  obtain ⟨hsub, hfree⟩ := hH
  have hcount := card_nsmul_le_card_nsmul (s := H) (t := univ)
    (fun (e : Finset (Fin (n + 1))) v ↦ v ∉ e) (m := n + 1 - r)
    (n := cliqueExtremalNumber n r k) (fun e he ↦ ?_) (fun v _ ↦ deletion_card_le hsub hfree v)
  · simpa [Nat.mul_comm H.card] using hcount
  · change n + 1 - r ≤ (univ.filter (fun v ↦ v ∉ e)).card
    simp [filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ e),
      (mem_powersetCard.mp (hsub he)).2]

private theorem density_succ_le {n r : ℕ} (k : ℕ) (hr : r ≤ n) :
    (cliqueExtremalNumber (n + 1) r k : ℝ) / (n + 1).choose r ≤
      (cliqueExtremalNumber n r k : ℝ) / n.choose r := by
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (hr.trans (Nat.le_succ n)))
    (by exact_mod_cast Nat.choose_pos hr)).2
  suffices h : cliqueExtremalNumber (n + 1) r k * n.choose r ≤
      cliqueExtremalNumber n r k * (n + 1).choose r by exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left (c := n + 1 - r) ?_ (by omega)
  calc
    _ = ((n + 1 - r) * cliqueExtremalNumber (n + 1) r k) * n.choose r := by ac_rfl
    _ ≤ ((n + 1) * cliqueExtremalNumber n r k) * n.choose r :=
      Nat.mul_le_mul_right _ (deletion_bound n r k)
    _ = cliqueExtremalNumber n r k * (n.choose r * (n + 1)) := by ac_rfl
    _ = _ := by rw [Nat.choose_mul_succ_eq]; ac_rfl

/-- The normalized extremal numbers have a limit in $[0,1]$. This existence result does
not determine the value asked for in Erdős Problem 712. -/
theorem erdos_712.variants.limit_exists (r k : ℕ) :
    ∃ π ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
        atTop (𝓝 π) := by
  cases r with
  | zero =>
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [extremal_zero hn]
  | succ r =>
    let a (m : ℕ) : ℝ :=
      (cliqueExtremalNumber (m + (r + 1)) (r + 1) k : ℝ) / (m + (r + 1)).choose (r + 1)
    have ha (m : ℕ) : a m ∈ Set.Icc (0 : ℝ) 1 := density_mem_Icc k (Nat.le_add_left _ _)
    have hanti : Antitone a := by
      apply antitone_nat_of_succ_le
      intro m
      simpa [a, Nat.succ_add] using density_succ_le k (Nat.le_add_left (r + 1) m)
    have hb : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨m, rfl⟩; exact (ha m).1⟩
    refine ⟨⨅ m, a m, ⟨le_ciInf (fun m ↦ (ha m).1), (ciInf_le hb 0).trans (ha 0).2⟩, ?_⟩
    exact (tendsto_add_atTop_iff_nat (r + 1)).mp (tendsto_atTop_ciInf hanti hb)

end Erdos712
