module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Miralaei, Ali Mohammadian, Behruz
   Tayfeh-Rezaie, "Bootstrap percolation on the Hamming graphs", arXiv:2403.05927,
   https://arxiv.org/abs/2403.05927, DOI: https://doi.org/10.1016/j.disc.2025.114713. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_05927/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeBootstrap
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gap Parameters and Upper Recurrence for Hamming Graph Edge Bootstrap Percolation

This module formalizes Section 3 up to Lemma `\ref{umeg}` of Miralaei--Mohammadian--Tayfeh-Rezaie
(`arXiv:2403.05927`), defining the integer gap parameters $f$ and $g$, the Cartesian box-product
decomposition $K_n^{d+1} \simeq_g K_n^d \square K_n$, and the inductive upper bound recurrence for
$m_e(K_n^d, r)$:

- `Papers.arxiv_2403_05927.gapF`: $f(n, d, r) = r - 1 - (n - 1)(d - 1)$ in `ℤ`.
- `Papers.arxiv_2403_05927.gapG`: $g(n, d, r) \in \{1, \dots, n\}$ defined piecewise from `gapF`.
- `Papers.arxiv_2403_05927.hammingBoxIso`: graph isomorphism
  `SimpleGraph.uniformHammingGraph (d + 1) n ≃g SimpleGraph.uniformHammingGraph d n □ ⊤`.
- `Papers.arxiv_2403_05927.edgeBootstrapNumber_uniformHammingGraph_le`: Lemma `\ref{umeg}`
  (`\eqref{sigma-me}`), proving
  $m_e(K_n^d, r) \le \sum_{i=0}^{n-1} m_e(K_n^{d-1}, r - i) + \binom{g}{2} n^{d-1}$ for
  $n, d \ge 1$.

## Source correspondence

Corresponds to `main.tex` lines 331--385:
- Equations for $f$ and $g$ (lines 337--346): `gapF`, `gapG`, and their API lemmas.
- Decomposition $K_n^{d+1} \simeq K_n^d \square K_n$: `hammingBoxIso`.
- Lemma `\ref{umeg}` (`\eqref{sigma-me}`): `edgeBootstrapNumber_uniformHammingGraph_le`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2403_05927

section GapParameters

/-- The integer gap parameter $f(n, d, r) = r - 1 - (n - 1)(d - 1)$. -/
def gapF (n d r : ℕ) : ℤ :=
  (r : ℤ) - 1 - ((n : ℤ) - 1) * ((d : ℤ) - 1)

/-- Definitional expansion of `gapF`. -/
theorem gapF_def (n d r : ℕ) :
    gapF n d r = (r : ℤ) - 1 - ((n : ℤ) - 1) * ((d : ℤ) - 1) := by
  rfl

/-- Evaluation lemma for `gapF`. -/
@[simp, grind =]
theorem gapF_apply (n d r : ℕ) :
    gapF n d r = (r : ℤ) - 1 - ((n : ℤ) - 1) * ((d : ℤ) - 1) := by
  rfl

/-- The truncated gap parameter $g(n, d, r)$: $1$ if $f \le -2$, $f + 2$ if $-1 \le f \le n - 2$,
and $n$ if $f \ge n - 1$. -/
def gapG (n d r : ℕ) : ℕ :=
  if gapF n d r ≤ -2 then 1
  else if gapF n d r ≤ (n : ℤ) - 2 then (gapF n d r + 2).toNat
  else n

/-- Definitional expansion of `gapG`. -/
theorem gapG_def (n d r : ℕ) :
    gapG n d r =
      if gapF n d r ≤ -2 then 1
      else if gapF n d r ≤ (n : ℤ) - 2 then (gapF n d r + 2).toNat
      else n := by
  rfl

/-- Lower branch of `gapG`: if `gapF n d r ≤ -2`, then `gapG n d r = 1`. -/
theorem gapG_of_le_neg_two {n d r : ℕ} (h : gapF n d r ≤ -2) : gapG n d r = 1 := by
  rw [gapG_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim]

/-- Middle branch of `gapG`: if `-1 ≤ gapF n d r` and `gapF n d r ≤ n - 2`, then
`gapG n d r = (gapF n d r + 2).toNat`. -/
theorem gapG_of_mem_Icc {n d r : ℕ} (hlo : -1 ≤ gapF n d r) (hhi : gapF n d r ≤ (n : ℤ) - 2) :
    gapG n d r = (gapF n d r + 2).toNat := by
  have h1 : ¬ gapF n d r ≤ -2 := by omega
  rw [gapG_def, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot hhi).elim]

/-- Upper branch of `gapG`: if `(n : ℤ) - 1 ≤ gapF n d r`, then `gapG n d r = n`. -/
theorem gapG_of_ge {n d r : ℕ} (_hn : 1 ≤ n) (h : (n : ℤ) - 1 ≤ gapF n d r) :
    gapG n d r = n := by
  have h1 : ¬ gapF n d r ≤ -2 := by omega
  have h2 : ¬ gapF n d r ≤ (n : ℤ) - 2 := by omega
  rw [gapG_def, ite_eq_right_iff.mpr fun hle ↦ (h1 hle).elim,
    ite_eq_right_iff.mpr fun hle ↦ (h2 hle).elim]

/-- Lower bound `1 ≤ gapG n d r` whenever `1 ≤ n`. -/
theorem one_le_gapG {n d r : ℕ} (hn : 1 ≤ n) : 1 ≤ gapG n d r := by
  rw [gapG_def]
  split_ifs with h1 h2 <;> omega

/-- Upper bound `gapG n d r ≤ n` whenever `1 ≤ n`. -/
theorem gapG_le_n {n d r : ℕ} (hn : 1 ≤ n) : gapG n d r ≤ n := by
  rw [gapG_def]
  split_ifs with h1 h2 <;> omega

/-- When `(n - 1) * d ≤ r` and `1 ≤ n`, `gapG n d r = n`. -/
theorem gapG_eq_n_of_le {n d r : ℕ} (hn : 1 ≤ n) (hr : (n - 1) * d ≤ r) :
    gapG n d r = n := by
  rw [gapG_def]
  have hzr : (((n - 1) * d : ℕ) : ℤ) ≤ r := by exact_mod_cast hr
  have hzn : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [Nat.cast_mul, hzn] at hzr
  have hid : ((n : ℤ) - 1) * ((d : ℤ) - 1) + ((n : ℤ) - 1) = ((n : ℤ) - 1) * (d : ℤ) := by
    ring
  have hf_ge : (n : ℤ) - 2 ≤ gapF n d r := by
    rw [gapF_apply]
    linarith
  split_ifs with h1 h2
  · have hn_le : n ≤ 1 := by omega
    have hneq : n = 1 := by omega
    subst hneq; rfl
  · have hfeq : gapF n d r = (n : ℤ) - 2 := by omega
    rw [hfeq]
    have : ((n : ℤ) - 2 + 2).toNat = n := by omega
    exact this
  · rfl

/-- Key threshold inequality in the non-saturated case `r < (n - 1) * d`:
`r ≤ (n - 1) * (d - 1) + gapG n d r - 1`. -/
theorem le_mul_add_gapG_sub_one {n d r : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hr : r < (n - 1) * d) :
    r ≤ (n - 1) * (d - 1) + gapG n d r - 1 := by
  have hzn : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hzd : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hf_lt : gapF n d r ≤ (n : ℤ) - 2 := by
    have hzr : (r : ℤ) < ((n - 1) * d : ℕ) := by exact_mod_cast hr
    rw [Nat.cast_mul, hzn] at hzr
    rw [gapF_apply]
    nlinarith
  have hmul_z : (((n - 1) * (d - 1) : ℕ) : ℤ) = ((n : ℤ) - 1) * ((d : ℤ) - 1) := by
    rw [Nat.cast_mul, hzn, hzd]
  rw [gapG_def]
  split_ifs with h1
  · rw [gapF_apply] at h1
    have hz : (r : ℤ) ≤ (((n - 1) * (d - 1) + 1 - 1 : ℕ) : ℤ) := by
      have h0 : 0 ≤ ((n - 1) * (d - 1) : ℕ) := Nat.zero_le _
      omega
    exact_mod_cast hz
  · have hpos : 0 ≤ gapF n d r + 2 := by omega
    have hg_one : 1 ≤ (gapF n d r + 2).toNat := by omega
    have hz : (r : ℤ) ≤ (((n - 1) * (d - 1) + (gapF n d r + 2).toNat - 1 : ℕ) : ℤ) := by
      have hsub1 : (((n - 1) * (d - 1) + (gapF n d r + 2).toNat - 1 : ℕ) : ℤ) =
          ((n - 1) * (d - 1) : ℕ) + (gapF n d r + 2).toNat - 1 := by
        omega
      rw [hsub1, hmul_z, Int.toNat_of_nonneg hpos, gapF_apply]
      omega
    exact_mod_cast hz

end GapParameters

section BoxDecomposition

/-- Graph isomorphism identifying the `(d + 1)`-dimensional Hamming graph `K_n^{d+1}` with
the Cartesian box product `K_n^d □ K_n`. -/
def hammingBoxIso (d n : ℕ) :
    uniformHammingGraph (d + 1) n ≃g
      uniformHammingGraph d n □ (⊤ : SimpleGraph (Fin n)) where
  toEquiv :=
    (uniformHammingGraphAddIsoBoxProd d 1 n).toEquiv.trans
      (Equiv.prodCongr (Equiv.refl _) (hammingGraphUniqueIsoTop (Fin 1) (Fin n)).toEquiv)
  map_rel_iff' {x y} := by
    have h1 := (uniformHammingGraphAddIsoBoxProd d 1 n).map_rel_iff' (a := x) (b := y)
    have h2 : (⊤ : SimpleGraph (Fin n)).Adj (x (Fin.natAdd d 0)) (y (Fin.natAdd d 0)) ↔
        (uniformHammingGraph 1 n).Adj
          (fun j : Fin 1 ↦ x (Fin.natAdd d j)) (fun j : Fin 1 ↦ y (Fin.natAdd d j)) :=
      (hammingGraphUniqueIsoTop (Fin 1) (Fin n)).map_rel_iff'
        (a := fun j : Fin 1 ↦ x (Fin.natAdd d j)) (b := fun j : Fin 1 ↦ y (Fin.natAdd d j))
    have hfun : (fun j : Fin 1 ↦ x (Fin.natAdd d j)) = (fun j : Fin 1 ↦ y (Fin.natAdd d j)) ↔
        x (Fin.natAdd d 0) = y (Fin.natAdd d 0) :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun j ↦ by rw [Fin.eq_zero j]; exact h⟩
    change ((uniformHammingGraph d n).Adj (fun i : Fin d ↦ x (Fin.castAdd 1 i))
          (fun i : Fin d ↦ y (Fin.castAdd 1 i)) ∧
        x (Fin.natAdd d 0) = y (Fin.natAdd d 0) ∨
      (⊤ : SimpleGraph (Fin n)).Adj (x (Fin.natAdd d 0)) (y (Fin.natAdd d 0)) ∧
        (fun i : Fin d ↦ x (Fin.castAdd 1 i)) = (fun i : Fin d ↦ y (Fin.castAdd 1 i))) ↔
      (uniformHammingGraph (d + 1) n).Adj x y
    rw [h2, ← hfun]
    simpa [boxProd_adj] using h1

@[simp]
theorem hammingBoxIso_apply (d n : ℕ) (x : Fin (d + 1) → Fin n) :
    hammingBoxIso d n x =
      (fun i : Fin d ↦ x (Fin.castAdd 1 i), x (Fin.natAdd d 0)) := by
  rfl

@[simp]
theorem hammingBoxIso_symm_apply (d n : ℕ) (p : (Fin d → Fin n) × Fin n) :
    (hammingBoxIso d n).symm p =
      Sum.elim p.1 (Function.const (Fin 1) p.2) ∘ finSumFinEquiv.symm := by
  rfl

end BoxDecomposition

section UpperRecurrence

private lemma uniformHammingGraph_edge_count_step (n d : ℕ) (hd : 1 ≤ d) :
    n * #(uniformHammingGraph (d - 1) n).edgeFinset + n.choose 2 * n ^ (d - 1) =
      #(uniformHammingGraph d n).edgeFinset := by
  have h1 := two_mul_card_edgeFinset_uniformHammingGraph (d - 1) n
  have h2 := two_mul_card_edgeFinset_uniformHammingGraph d n
  have hpow : n ^ d = n * n ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hch2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    omega
  have hdouble :
      2 * (n * #(uniformHammingGraph (d - 1) n).edgeFinset + n.choose 2 * n ^ (d - 1)) =
        2 * #(uniformHammingGraph d n).edgeFinset := by
    calc
      2 * (n * #(uniformHammingGraph (d - 1) n).edgeFinset + n.choose 2 * n ^ (d - 1))
          = n * (2 * #(uniformHammingGraph (d - 1) n).edgeFinset) +
              (2 * n.choose 2) * n ^ (d - 1) := by ring
      _ = n * (n ^ (d - 1) * ((n - 1) * (d - 1))) + n * (n - 1) * n ^ (d - 1) := by
          rw [h1, hch2]
      _ = n * n ^ (d - 1) * ((n - 1) * ((d - 1) + 1)) := by ring
      _ = n ^ d * ((n - 1) * d) := by rw [← hpow, show (d - 1) + 1 = d by omega]
      _ = 2 * #(uniformHammingGraph d n).edgeFinset := h2.symm
  omega

private lemma mem_graphBootstrapIter_of_incident_active {V : Type*} [Finite V]
    {G : SimpleGraph V} {r : ℕ} {E₀ : Set G.edgeSet} {t : ℕ} {v : V}
    (hinc : r ≤ ({e' : G.edgeSet |
      e' ∈ G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ t ∧ v ∈ e'.1}).ncard) :
    ∀ e : G.edgeSet, v ∈ e.1 →
      e ∈ G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ (t + 1) := by
  intro e hv
  rw [graphBootstrapIter_succ, mem_graphBootstrapStep_starGraph_iff]
  by_cases he : e ∈ G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ t
  · exact Or.inl he
  · right
    refine ⟨v, hv, hinc.trans (Set.ncard_le_ncard (fun e' he' ↦ ?_) (Set.toFinite _))⟩
    exact ⟨he'.1, he'.2, fun heq ↦ he (heq ▸ he'.1)⟩

private lemma boxProd_lift_iter_subset {V : Type*} [Finite V] {H : SimpleGraph V}
    {n r i : ℕ} (hi : i < n) (Eᵢ : Set H.edgeSet)
    {E₀ : Set (H □ (⊤ : SimpleGraph (Fin n))).edgeSet} {t₀ : ℕ}
    (hEᵢ_sub : (H.boxProdLeft (⊤ : SimpleGraph (Fin n)) ⟨i, hi⟩).mapEdgeSet '' Eᵢ ⊆
      (H □ (⊤ : SimpleGraph (Fin n))).graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ t₀)
    (hcross : ∀ v : V, ∀ j : Fin i,
      (⟨s((v, ⟨i, hi⟩), (v, ⟨j.1, j.2.trans hi⟩)),
          boxProd_adj_right.mpr (by simp [Fin.ext_iff]; omega)⟩ :
        (H □ (⊤ : SimpleGraph (Fin n))).edgeSet) ∈
      (H □ (⊤ : SimpleGraph (Fin n))).graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ t₀) :
    ∀ t : ℕ,
      (H.boxProdLeft (⊤ : SimpleGraph (Fin n)) ⟨i, hi⟩).mapEdgeSet ''
        H.graphBootstrapIter (starGraph (0 : Fin (r - i + 2))) Eᵢ t ⊆
      (H □ (⊤ : SimpleGraph (Fin n))).graphBootstrapIter (starGraph (0 : Fin (r + 2)))
        E₀ (t₀ + t) := by
  intro t
  let G := H □ (⊤ : SimpleGraph (Fin n))
  let lift := (H.boxProdLeft (⊤ : SimpleGraph (Fin n)) ⟨i, hi⟩).mapEdgeSet
  change lift '' H.graphBootstrapIter (starGraph (0 : Fin (r - i + 2))) Eᵢ t ⊆
    G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ (t₀ + t)
  induction t with
  | zero => simpa [lift] using hEᵢ_sub
  | succ t ih =>
    rintro e ⟨eH, heH, rfl⟩
    rw [graphBootstrapIter_succ, mem_graphBootstrapStep_starGraph_iff] at heH
    rw [← Nat.add_assoc, graphBootstrapIter_succ, mem_graphBootstrapStep_starGraph_iff]
    rcases heH with heH | ⟨v, hv, hcard⟩
    · exact Or.inl (ih ⟨eH, heH, rfl⟩)
    · right
      have hv_lift : (v, (⟨i, hi⟩ : Fin n)) ∈ (lift eH).1 := by
        obtain ⟨er, hr⟩ := eH
        induction er using Sym2.inductionOn with | _ a b =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [lift, Hom.mapEdgeSet]
      refine ⟨(v, ⟨i, hi⟩), hv_lift, ?_⟩
      let S_H : Set G.edgeSet :=
        lift '' {e' : H.edgeSet |
          e' ∈ H.graphBootstrapIter (starGraph (0 : Fin (r - i + 2))) Eᵢ t ∧
            v ∈ e'.1 ∧ e' ≠ eH}
      let fcross : Fin i → G.edgeSet := fun j ↦
        ⟨s((v, (⟨i, hi⟩ : Fin n)), (v, ⟨j.1, j.2.trans hi⟩)),
          boxProd_adj_right.mpr (by simp [Fin.ext_iff]; omega)⟩
      let S_cross : Set G.edgeSet := fcross '' Set.univ
      have hdisj : Disjoint S_H S_cross := by
        rw [Set.disjoint_left]
        rintro e' ⟨eH', -, rfl⟩ ⟨j, -, hj_eq⟩
        obtain ⟨er, hr⟩ := eH'
        induction er using Sym2.inductionOn with | _ a b =>
        have hsym := congrArg Subtype.val hj_eq
        change s((v, (⟨i, hi⟩ : Fin n)), (v, (⟨j.1, j.2.trans hi⟩ : Fin n))) =
          s((a, (⟨i, hi⟩ : Fin n)), (b, (⟨i, hi⟩ : Fin n))) at hsym
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, hb⟩ | ⟨_, hb⟩
        · have hji : j.1 = i := congrArg (fun p : V × Fin n ↦ p.2.1) hb
          omega
        · have hji : j.1 = i := congrArg (fun p : V × Fin n ↦ p.2.1) hb
          omega
      have hsub : S_H ∪ S_cross ⊆ {e' : G.edgeSet |
          e' ∈ G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ (t₀ + t) ∧
            (v, (⟨i, hi⟩ : Fin n)) ∈ e'.1 ∧ e' ≠ lift eH} := by
        rintro e' (⟨eH', ⟨heH'_it, hv', hne'⟩, rfl⟩ | ⟨j, -, rfl⟩)
        · refine ⟨ih ⟨eH', heH'_it, rfl⟩, ?_, fun heq ↦ hne' (lift.injective heq)⟩
          obtain ⟨er, hr⟩ := eH'
          induction er using Sym2.inductionOn with | _ a b =>
          rcases Sym2.mem_iff.mp hv' with rfl | rfl <;> simp [lift, Hom.mapEdgeSet]
        · refine ⟨graphBootstrapIter_mono_step G (starGraph (0 : Fin (r + 2))) E₀
              (Nat.le_add_right t₀ t) (hcross v j),
            Sym2.mem_mk_left _ _, fun heq ↦ ?_⟩
          obtain ⟨er, hr⟩ := eH
          induction er using Sym2.inductionOn with | _ a b =>
          have hsym := congrArg Subtype.val heq
          change s((v, (⟨i, hi⟩ : Fin n)), (v, (⟨j.1, j.2.trans hi⟩ : Fin n))) =
            s((a, (⟨i, hi⟩ : Fin n)), (b, (⟨i, hi⟩ : Fin n))) at hsym
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, hb⟩ | ⟨_, hb⟩
          · have hji : j.1 = i := congrArg (fun p : V × Fin n ↦ p.2.1) hb
            omega
          · have hji : j.1 = i := congrArg (fun p : V × Fin n ↦ p.2.1) hb
            omega
      have hcard_SH : S_H.ncard = ({e' : H.edgeSet |
          e' ∈ H.graphBootstrapIter (starGraph (0 : Fin (r - i + 2))) Eᵢ t ∧
            v ∈ e'.1 ∧ e' ≠ eH}).ncard :=
        Set.ncard_image_of_injective _ lift.injective
      have hinj_cross : Injective fcross := by
        intro j₁ j₂ hj
        have hsym := congrArg Subtype.val hj
        change s((v, (⟨i, hi⟩ : Fin n)), (v, (⟨j₁.1, j₁.2.trans hi⟩ : Fin n))) =
          s((v, (⟨i, hi⟩ : Fin n)), (v, (⟨j₂.1, j₂.2.trans hi⟩ : Fin n))) at hsym
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.ext (congrArg (fun p : V × Fin n ↦ p.2.1) h2)
        · have hji : i = j₂.1 := congrArg (fun p : V × Fin n ↦ p.2.1) h1
          omega
      have hcard_Scross : S_cross.ncard = i := by
        rw [Set.ncard_image_of_injective _ hinj_cross, Set.ncard_univ, Nat.card_fin]
      have hunion_ncard : (S_H ∪ S_cross).ncard = S_H.ncard + S_cross.ncard :=
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      have hle_union : r ≤ (S_H ∪ S_cross).ncard := by
        rw [hunion_ncard, hcard_SH, hcard_Scross]
        omega
      exact hle_union.trans (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- **Upper recurrence for edge bootstrap percolation on Hamming graphs**: for positive integers
`n` and `d` (`1 ≤ n`, `1 ≤ d`) and any threshold `r : ℕ`,
$$m_e(K_n^d, r) \le \sum_{i=0}^{n-1} m_e(K_n^{d-1}, r - i) + \binom{g(n, d, r)}{2} n^{d-1}.$$
Note that truncated subtraction `r - i` in `ℕ` gives `0` for negative thresholds, matching
`SimpleGraph.edgeBootstrapNumber G 0 = 0`. -/
theorem edgeBootstrapNumber_uniformHammingGraph_le (n d r : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (uniformHammingGraph d n).edgeBootstrapNumber r ≤
      (∑ i ∈ Finset.range n, (uniformHammingGraph (d - 1) n).edgeBootstrapNumber (r - i)) +
        (gapG n d r).choose 2 * n ^ (d - 1) := by
  by_cases hsat : (n - 1) * d ≤ r
  · have hg : gapG n d r = n := gapG_eq_n_of_le hn hsat
    have hsat_self : ∀ v : Fin d → Fin n, (uniformHammingGraph d n).degree v ≤ r := fun v ↦ by
      rw [degree_uniformHammingGraph]
      exact hsat
    have hsat_sub : ∀ i ∈ Finset.range n,
        (uniformHammingGraph (d - 1) n).edgeBootstrapNumber (r - i) =
          #(uniformHammingGraph (d - 1) n).edgeFinset := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      apply edgeBootstrapNumber_eq_card_edgeFinset_of_forall_degree_le
      intro v
      rw [degree_uniformHammingGraph]
      have hmul : (n - 1) * d = (n - 1) * (d - 1) + (n - 1) := by
        calc
          (n - 1) * d = (n - 1) * ((d - 1) + 1) := by congr 1; omega
          _ = (n - 1) * (d - 1) + (n - 1) := by ring
      omega
    rw [edgeBootstrapNumber_eq_card_edgeFinset_of_forall_degree_le hsat_self, hg,
      Finset.sum_congr rfl hsat_sub, Finset.sum_const, Finset.card_range, smul_eq_mul,
      uniformHammingGraph_edge_count_step n d hd]
  · push Not at hsat
    have hd_succ : (d - 1) + 1 = d := by omega
    let H := uniformHammingGraph (d - 1) n
    let G := H □ (⊤ : SimpleGraph (Fin n))
    have hiso : uniformHammingGraph d n ≃g G :=
      (hammingGraphCongr (finCongr hd_succ.symm) (Equiv.refl (Fin n))).trans
        (hammingBoxIso (d - 1) n)
    rw [Iso.edgeBootstrapNumber_eq hiso r]
    let g := gapG n d r
    have hg_pos : 1 ≤ g := one_le_gapG hn
    have hg_le : g ≤ n := gapG_le_n hn
    have hthr : r ≤ (n - 1) * (d - 1) + g - 1 := le_mul_add_gapG_sub_one hn hd hsat
    have hex : ∀ i : Fin n, ∃ Eᵢ : Set H.edgeSet,
        H.IsGraphPercolating (starGraph (0 : Fin (r - i.1 + 2))) Eᵢ ∧
          Eᵢ.ncard = H.edgeBootstrapNumber (r - i.1) := fun i ↦ by
      rw [edgeBootstrapNumber_def]
      exact H.exists_isGraphPercolating_ncard_eq (starGraph (0 : Fin (r - i.1 + 2)))
    choose Eᵢ hEᵢ_perc hEᵢ_card using hex
    have hEᵢ_steps : ∀ i : Fin n, ∃ t : ℕ,
        H.graphBootstrapIter (starGraph (0 : Fin (r - i.1 + 2))) (Eᵢ i) t = Set.univ :=
      fun i ↦ isGraphPercolating_iff.mp (hEᵢ_perc i)
    choose tᵢ htᵢ using hEᵢ_steps
    let lift : Fin n → H.edgeSet ↪ G.edgeSet := fun i ↦
      (H.boxProdLeft (⊤ : SimpleGraph (Fin n)) i).mapEdgeSet
    let E_horiz : Set G.edgeSet := ⋃ i : Fin n, lift i '' Eᵢ i
    let E_cross : Set G.edgeSet :=
      {e : G.edgeSet | ∃ (v : Fin (d - 1) → Fin n) (i j : Fin n),
        i.1 < j.1 ∧ j.1 < g ∧ e.1 = s((v, i), (v, j))}
    let E₀ : Set G.edgeSet := E_horiz ∪ E_cross
    have hE_horiz_card : E_horiz.ncard ≤ ∑ i : Fin n, H.edgeBootstrapNumber (r - i.1) := by
      have hunion : ∀ s : Finset (Fin n),
          (⋃ i ∈ s, lift i '' Eᵢ i).ncard ≤ ∑ i ∈ s, (lift i '' Eᵢ i).ncard := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      have heq_univ : E_horiz = ⋃ i ∈ (Finset.univ : Finset (Fin n)), lift i '' Eᵢ i := by
        ext e; simp [E_horiz]
      rw [heq_univ]
      calc (⋃ i ∈ (Finset.univ : Finset (Fin n)), lift i '' Eᵢ i).ncard
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), (lift i '' Eᵢ i).ncard := hunion Finset.univ
        _ = ∑ i : Fin n, H.edgeBootstrapNumber (r - i.1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Set.ncard_image_of_injective _ (lift i).injective, hEᵢ_card i]
    have hE_cross_card : E_cross.ncard ≤ g.choose 2 * n ^ (d - 1) := by
      let pairs : Finset (Fin g × Fin g) :=
        (Finset.univ : Finset (Fin g × Fin g)).filter (fun p ↦ p.1.1 < p.2.1)
      have hpairs_card : pairs.card = g.choose 2 := by
        have hbij : pairs.card = (Finset.univ.powersetCard 2 : Finset (Finset (Fin g))).card := by
          refine Finset.card_bij
            (fun p _ ↦ ({p.1, p.2} : Finset (Fin g))) ?_ ?_ ?_
          · intro ⟨a, b⟩ hp
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, Finset.card_pair (Fin.ne_of_lt hp.2)⟩
          · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
            rw [Finset.mem_filter] at hp₁ hp₂
            have h12 : a₁ < b₁ := hp₁.2
            have h22 : a₂ < b₂ := hp₂.2
            have ha : a₁ = a₂ := by
              have h1mem : a₁ ∈ ({a₂, b₂} : Finset (Fin g)) := by
                rw [← heq]; exact Finset.mem_insert_self _ _
              have h2mem : a₂ ∈ ({a₁, b₁} : Finset (Fin g)) := by
                rw [heq]; exact Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp h1mem with h1a | h1b
              · exact h1a
              · rcases Finset.mem_insert.mp h2mem with h2a | h2b
                · exact h2a.symm
                · rw [Finset.mem_singleton] at h1b h2b
                  have ha1 : a₁.1 < b₁.1 := hp₁.2
                  have ha2 : a₂.1 < b₂.1 := hp₂.2
                  have : a₁.1 = b₂.1 := congrArg Fin.val h1b
                  have : a₂.1 = b₁.1 := congrArg Fin.val h2b
                  omega
            have hb : b₁ = b₂ := by
              have h1mem : b₁ ∈ ({a₂, b₂} : Finset (Fin g)) := by
                rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have h2mem : b₂ ∈ ({a₁, b₁} : Finset (Fin g)) := by
                rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              rcases Finset.mem_insert.mp h1mem with h1a | h1b
              · rcases Finset.mem_insert.mp h2mem with h2a | h2b
                · have ha1 : a₁.1 < b₁.1 := hp₁.2
                  have ha2 : a₂.1 < b₂.1 := hp₂.2
                  have : b₁.1 = a₂.1 := congrArg Fin.val h1a
                  have : b₂.1 = a₁.1 := congrArg Fin.val h2a
                  omega
                · rw [Finset.mem_singleton] at h2b
                  exact h2b.symm
              · exact Finset.mem_singleton.mp h1b
            exact Prod.ext ha hb
          · intro s hs
            rw [Finset.mem_powersetCard] at hs
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm _ _⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      let dom := (Fin (d - 1) → Fin n) × {p : Fin g × Fin g // p.1.1 < p.2.1}
      let φ : dom → G.edgeSet := fun q ↦
        ⟨s((q.1, ⟨q.2.1.1.1, q.2.1.1.2.trans_le hg_le⟩),
            (q.1, ⟨q.2.1.2.1, q.2.1.2.2.trans_le hg_le⟩)),
          boxProd_adj_right.mpr (by
            have hne : q.2.1.1.1 < q.2.1.2.1 := q.2.2
            simp [Fin.ext_iff]
            omega)⟩
      have hsub_range : E_cross ⊆ Set.range φ := by
        rintro e ⟨v, i, j, hij, hjg, he_eq⟩
        refine ⟨⟨v, ⟨(⟨i.1, hij.trans hjg⟩, ⟨j.1, hjg⟩), hij⟩⟩, ?_⟩
        apply Subtype.ext
        exact he_eq.symm
      have hdom_card : Fintype.card dom = g.choose 2 * n ^ (d - 1) := by
        have hsub_card : Fintype.card {p : Fin g × Fin g // p.1.1 < p.2.1} = g.choose 2 := by
          rw [← hpairs_card, ← Fintype.card_coe pairs]
          refine Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
          simp [pairs]
        rw [Fintype.card_prod, hsub_card, Fintype.card_pi]
        simp [mul_comm]
      calc E_cross.ncard
          ≤ (Set.range φ).ncard := Set.ncard_le_ncard hsub_range (Set.toFinite _)
        _ ≤ Nat.card dom := by
            rw [← Set.image_univ, ← Set.ncard_univ]
            exact Set.ncard_image_le
        _ = g.choose 2 * n ^ (d - 1) := by rw [Nat.card_eq_fintype_card, hdom_card]
    have hE₀_card : E₀.ncard ≤
        (∑ i ∈ Finset.range n, H.edgeBootstrapNumber (r - i)) + g.choose 2 * n ^ (d - 1) := by
      have hsum_eq : (∑ i : Fin n, H.edgeBootstrapNumber (r - i.1)) =
          ∑ i ∈ Finset.range n, H.edgeBootstrapNumber (r - i) :=
        Fin.sum_univ_eq_sum_range (fun i ↦ H.edgeBootstrapNumber (r - i)) n
      calc E₀.ncard
          ≤ E_horiz.ncard + E_cross.ncard := Set.ncard_union_le _ _
        _ ≤ (∑ i : Fin n, H.edgeBootstrapNumber (r - i.1)) + g.choose 2 * n ^ (d - 1) :=
            Nat.add_le_add hE_horiz_card hE_cross_card
        _ = (∑ i ∈ Finset.range n, H.edgeBootstrapNumber (r - i)) + g.choose 2 * n ^ (d - 1) := by
            rw [hsum_eq]
    let stepTime : ℕ → ℕ :=
      Nat.rec 0 fun i acc ↦ acc + (if h : i < n then tᵢ ⟨i, h⟩ else 0) + 1
    have hstage_active : ∀ m ≤ n, ∀ j : Fin n, j.1 < m →
        ∀ v : Fin (d - 1) → Fin n, ∀ e : G.edgeSet, (v, j) ∈ e.1 →
          e ∈ G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ (stepTime m) := by
      intro m
      induction m with
      | zero => intro _ _ hj; exact (Nat.not_lt_zero _ hj).elim
      | succ m ih =>
        intro hm j hj
        have hm_le : m ≤ n := Nat.le_of_succ_le hm
        have hm_lt : m < n := hm
        have hstep_eq : stepTime (m + 1) = stepTime m + tᵢ ⟨m, hm_lt⟩ + 1 := by
          simp [stepTime, hm_lt]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjm
        · intro v e hev
          rw [hstep_eq]
          exact graphBootstrapIter_mono_step G (starGraph (0 : Fin (r + 2))) E₀
            (by omega : stepTime m ≤ stepTime m + tᵢ ⟨m, hm_lt⟩ + 1)
            (ih hm_le j hjm v e hev)
        · have hj_eq : j = ⟨m, hm_lt⟩ := Fin.ext hjm
          rw [hj_eq]
          have hcross_m : ∀ v : Fin (d - 1) → Fin n, ∀ k : Fin m,
              (⟨s((v, ⟨m, hm_lt⟩), (v, ⟨k.1, k.2.trans hm_lt⟩)),
                  boxProd_adj_right.mpr (by simp [Fin.ext_iff]; omega)⟩ : G.edgeSet) ∈
                G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ (stepTime m) := by
            intro v k
            exact ih hm_le ⟨k.1, k.2.trans hm_lt⟩ k.2 v _ (Sym2.mem_mk_right _ _)
          have hEₘ_sub : (lift ⟨m, hm_lt⟩) '' Eᵢ ⟨m, hm_lt⟩ ⊆
              G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ (stepTime m) := by
            intro e he
            exact subset_graphBootstrapIter G (starGraph (0 : Fin (r + 2))) E₀ (stepTime m)
              (Or.inl (Set.mem_iUnion.mpr ⟨⟨m, hm_lt⟩, he⟩))
          have hlift_all := boxProd_lift_iter_subset hm_lt (Eᵢ ⟨m, hm_lt⟩) hEₘ_sub hcross_m
            (tᵢ ⟨m, hm_lt⟩)
          rw [htᵢ ⟨m, hm_lt⟩, Set.image_univ] at hlift_all
          intro v e hev
          rw [hstep_eq]
          refine mem_graphBootstrapIter_of_incident_active (v := (v, ⟨m, hm_lt⟩)) ?_ e hev
          let f_H : (H.neighborSet v) → G.edgeSet := fun w ↦
            ⟨s((v, ⟨m, hm_lt⟩), (w.1, ⟨m, hm_lt⟩)),
              boxProd_adj_left.mpr w.2⟩
          let S_H_inc : Set G.edgeSet := f_H '' Set.univ
          let f_prev : Fin m → G.edgeSet := fun k ↦
            ⟨s((v, ⟨m, hm_lt⟩), (v, ⟨k.1, k.2.trans hm_lt⟩)),
              boxProd_adj_right.mpr (by simp [Fin.ext_iff]; omega)⟩
          let S_prev : Set G.edgeSet := f_prev '' Set.univ
          let f_next : Fin (g - (m + 1)) → G.edgeSet := fun k ↦
            ⟨s((v, ⟨m, hm_lt⟩), (v, ⟨m + 1 + k.1, by omega⟩)),
              boxProd_adj_right.mpr (by simp [Fin.ext_iff]; omega)⟩
          let S_next : Set G.edgeSet := f_next '' Set.univ
          have hinj_H : Injective f_H := fun w₁ w₂ hw ↦ by
            have hsym := congrArg Subtype.val hw
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Subtype.ext (congrArg Prod.fst h2)
            · have hvw : v = w₂.1 := congrArg Prod.fst h1
              exact absurd hvw (H.ne_of_adj w₂.2)
          have hinj_prev : Injective f_prev := fun k₁ k₂ hk ↦ by
            have hsym := congrArg Subtype.val hk
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Fin.ext (congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h2)
            · have : m = k₂.1 := congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h1
              omega
          have hinj_next : Injective f_next := fun k₁ k₂ hk ↦ by
            have hsym := congrArg Subtype.val hk
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
            · have : m + 1 + k₁.1 = m + 1 + k₂.1 :=
                congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h2
              exact Fin.ext (by omega)
            · have : m = m + 1 + k₂.1 :=
                congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h1
              omega
          have hdisj_Hp : Disjoint S_H_inc S_prev := by
            rw [Set.disjoint_left]
            rintro e' ⟨w, -, rfl⟩ ⟨k, -, hk⟩
            have hsym := congrArg Subtype.val hk
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
            · have : k.1 = m := congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h2
              omega
            · have : k.1 = m := congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h2
              omega
          have hdisj_Hn : Disjoint S_H_inc S_next := by
            rw [Set.disjoint_left]
            rintro e' ⟨w, -, rfl⟩ ⟨k, -, hk⟩
            have hsym := congrArg Subtype.val hk
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
            · have : m + 1 + k.1 = m :=
                congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h2
              omega
            · have : m + 1 + k.1 = m :=
                congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h2
              omega
          have hdisj_pn : Disjoint S_prev S_next := by
            rw [Set.disjoint_left]
            rintro e' ⟨k₁, -, rfl⟩ ⟨k₂, -, hk⟩
            have hsym := congrArg Subtype.val hk
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
            · have : m + 1 + k₂.1 = k₁.1 :=
                congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h2
              omega
            · have : m + 1 + k₂.1 = m :=
                congrArg (fun p : (Fin (d - 1) → Fin n) × Fin n ↦ p.2.1) h2
              omega
          have hsub_inc : S_H_inc ∪ (S_prev ∪ S_next) ⊆ {e' : G.edgeSet |
              e' ∈ G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀
                (stepTime m + tᵢ ⟨m, hm_lt⟩) ∧ (v, ⟨m, hm_lt⟩) ∈ e'.1} := by
            rintro e' (⟨w, -, rfl⟩ | ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩)
            · refine ⟨hlift_all ⟨⟨s(v, w.1), w.2⟩, rfl⟩, Sym2.mem_mk_left _ _⟩
            · refine ⟨graphBootstrapIter_mono_step G (starGraph (0 : Fin (r + 2))) E₀
                  (Nat.le_add_right _ _) (hcross_m v k), Sym2.mem_mk_left _ _⟩
            · have hmemE0 : f_next k ∈ E₀ := by
                refine Or.inr ⟨v, ⟨m, hm_lt⟩, ⟨m + 1 + k.1, by omega⟩, ?_, ?_, rfl⟩
                · dsimp; omega
                · dsimp; omega
              exact ⟨subset_graphBootstrapIter G (starGraph (0 : Fin (r + 2))) E₀ _ hmemE0,
                Sym2.mem_mk_left _ _⟩
          have hcard_H : S_H_inc.ncard = (n - 1) * (d - 1) := by
            rw [Set.ncard_image_of_injective _ hinj_H, Set.ncard_univ, Nat.card_coe_set_eq,
              H.ncard_neighborSet, degree_uniformHammingGraph]
          have hcard_prev : S_prev.ncard = m := by
            rw [Set.ncard_image_of_injective _ hinj_prev, Set.ncard_univ, Nat.card_fin]
          have hcard_next : S_next.ncard = g - (m + 1) := by
            rw [Set.ncard_image_of_injective _ hinj_next, Set.ncard_univ, Nat.card_fin]
          have hcard_un : (S_H_inc ∪ (S_prev ∪ S_next)).ncard =
              (n - 1) * (d - 1) + m + (g - (m + 1)) := by
            rw [Set.ncard_union_eq (Disjoint.union_right hdisj_Hp hdisj_Hn)
                (Set.toFinite _) (Set.toFinite _),
              Set.ncard_union_eq hdisj_pn (Set.toFinite _) (Set.toFinite _),
              hcard_H, hcard_prev, hcard_next, add_assoc]
          have hr_le : r ≤ (n - 1) * (d - 1) + m + (g - (m + 1)) := by omega
          exact (hr_le.trans_eq hcard_un.symm).trans (Set.ncard_le_ncard hsub_inc (Set.toFinite _))
    have hperc : G.IsGraphPercolating (starGraph (0 : Fin (r + 2))) E₀ := by
      rw [isGraphPercolating_iff]
      refine ⟨stepTime n, Set.eq_univ_iff_forall.mpr fun e ↦ ?_⟩
      obtain ⟨er, hr⟩ := e
      induction er using Sym2.inductionOn with | _ p₁ p₂ =>
      exact hstage_active n le_rfl p₁.2 p₁.2.isLt p₁.1 ⟨s(p₁, p₂), hr⟩ (Sym2.mem_mk_left _ _)
    rw [edgeBootstrapNumber_def]
    exact (G.weakSaturationNumber_le_ncard hperc).trans hE₀_card

end UpperRecurrence

end Papers.arxiv_2403_05927
