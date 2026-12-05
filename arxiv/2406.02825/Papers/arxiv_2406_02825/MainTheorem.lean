module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Ruijun Wang, Tianhao Wang,
   "Continuous Edge Chromatic Numbers of Abelian Group Actions", arXiv:2406.02825v1,
   https://arxiv.org/abs/2406.02825v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02825.StdEdgeColoring

import Mathlib.Data.Nat.Find

/-!
# Main Theorem: Continuous Edge Chromatic Number of $F(S, 2^{\mathbb{Z}^n})$

This module formalizes Theorem `\label{thm:1.1}` and the Main Theorem of `arXiv:2406.02825v1`
(Gao, Wang, and Wang, 2024) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): for every $n \ge 1$ and every finite symmetric generating set
$S \subseteq \mathbb{Z}^n \setminus \{0\}$ of $\mathbb{Z}^n$, the Schreier graph
$G = F(S, 2^{\mathbb{Z}^n})$ admits a continuous proper edge $(|S| + 1)$-coloring, and therefore
$$
  \chi'_c(F(S, 2^{\mathbb{Z}^n})) = \chi'(F(S, 2^{\mathbb{Z}^n})) + 1 = |S| + 1.
$$

## Main declarations

- `Papers.arxiv_2406_02825.exists_continuousProperEdgeColoring_schreierGraph`: existence of a
  continuous proper edge $(|S| + 1)$-coloring of `Descriptive.schreierGraph (S : Set (Fin n → ℤ))`
  for every $n \ge 1$ and finite symmetric $0$-free generating set $S \subseteq \mathbb{Z}^n$.
- `Papers.arxiv_2406_02825.contEdgeChromaticNumber_schreierGraph_eq_card_add_one`: exact
  evaluation $\chi'_c(G) = \chi'(G) + 1 = |S| + 1$.
- `Papers.arxiv_2406_02825.mainTheorem_nonstandard_two_dim_witness`: joint non-vacuity witness
  on $\mathbb{Z}^2$ with the non-standard symmetric generating set
  $S = \{\pm (1, 0), \pm (0, 1), \pm (1, 1)\}$ ($\chi'(G) = 6$, $\chi'_c(G) = 7$).

## Source correspondence

- `main.tex` (lines 99--101, and lines 742--776,
  Main Theorem), `arXiv:2406.02825v1`:
  - Partition $S = \bigcup_{i=0}^m S_i$ into maximal linearly independent symmetric subsets with
    dilation steps $k_r > 0$ (`Descriptive.exists_linIndepSymm_partition`).
  - Reverse induction on $i = m, \dots, 0$ selecting $a \le \alpha = 3^n m$ so that the
    $a \beta s_0$-shifted core avoids all previously placed shifted cores $\bigcup_{j > i} K_j$,
    combining `shiftedCoreColoringOfRegionMap` colorings across the edge-disjoint Schreier
    subgraphs $G_i$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_02825

open Descriptive PaperLib.Descriptive SimpleGraph PaperLib.SimpleGraph Combinatorics.Grid

section PartitionDilationHelpers

private lemma nsmul_mem_closure_of_step {n : ℕ} {S₁ S₂ : Finset (Fin n → ℤ)} {k : ℕ}
    (hstep : ∀ s ∈ S₁, k • s ∈ AddSubgroup.closure (S₂ : Set (Fin n → ℤ)))
    {x : Fin n → ℤ} (hx : x ∈ AddSubgroup.closure (S₁ : Set (Fin n → ℤ))) :
    k • x ∈ AddSubgroup.closure (S₂ : Set (Fin n → ℤ)) := by
  let H : AddSubgroup (Fin n → ℤ) :=
    { carrier := {y | k • y ∈ AddSubgroup.closure (S₂ : Set (Fin n → ℤ))}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change k • (a + b) ∈ AddSubgroup.closure (S₂ : Set (Fin n → ℤ))
        rw [smul_add]
        exact AddSubgroup.add_mem _ ha hb
      neg_mem' := fun {a} ha ↦ by
        change k • (-a) ∈ AddSubgroup.closure (S₂ : Set (Fin n → ℤ))
        rw [smul_neg]
        exact AddSubgroup.neg_mem _ ha }
  have hle : AddSubgroup.closure (S₁ : Set (Fin n → ℤ)) ≤ H :=
    (AddSubgroup.closure_le H).mpr fun s hs ↦ hstep s hs
  exact hle hx

private lemma partial_prod_nsmul_mem_closure {n m : ℕ}
    {S_part : Fin (m + 1) → Finset (Fin n → ℤ)} {kStep : Fin m → ℕ}
    (hstep : ∀ r : Fin m, ∀ s ∈ S_part r.succ,
      kStep r • s ∈ AddSubgroup.closure (S_part r.castSucc : Set (Fin n → ℤ)))
    {s₀ : Fin n → ℤ} (hs₀ : s₀ ∈ S_part (Fin.last m)) :
    ∀ (d : ℕ) (i : Fin (m + 1)), i.val + d = m →
      (∏ r ∈ Finset.univ.filter (fun r : Fin m ↦ i.val ≤ r.val), kStep r) • s₀ ∈
        AddSubgroup.closure (S_part i : Set (Fin n → ℤ)) := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have hilast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hilast
    have hemp : Finset.univ.filter (fun r : Fin m ↦ (Fin.last m).val ≤ r.val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      simp only [Fin.val_last, not_le]
      exact r.isLt
    rw [hemp, Finset.prod_empty, one_smul]
    exact AddSubgroup.subset_closure hs₀
  | succ d ih =>
    intro i hi
    have hilt : i.val < m := by omega
    let r₀ : Fin m := ⟨i.val, hilt⟩
    have hrcast : r₀.castSucc = i := Fin.ext rfl
    have hrsucc_eq : r₀.succ.val + d = m := by dsimp [r₀]; omega
    have hih := ih r₀.succ hrsucc_eq
    have hmem := nsmul_mem_closure_of_step (hstep r₀) hih
    rw [hrcast] at hmem
    have hfilt :
        Finset.univ.filter (fun r : Fin m ↦ i.val ≤ r.val) =
          insert r₀ (Finset.univ.filter (fun r : Fin m ↦ r₀.succ.val ≤ r.val)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, r₀, Fin.val_succ]
      omega
    have hr₀_not : r₀ ∉ Finset.univ.filter (fun r : Fin m ↦ r₀.succ.val ≤ r.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀, Fin.val_succ, not_le]
      omega
    rw [hfilt, Finset.prod_insert hr₀_not, mul_comm, mul_nsmul]
    exact hmem

private lemma full_prod_zsmul_mem_closure {n m : ℕ}
    {S_part : Fin (m + 1) → Finset (Fin n → ℤ)} {kStep : Fin m → ℕ}
    (hstep : ∀ r : Fin m, ∀ s ∈ S_part r.succ,
      kStep r • s ∈ AddSubgroup.closure (S_part r.castSucc : Set (Fin n → ℤ)))
    {s₀ : Fin n → ℤ} (hs₀ : s₀ ∈ S_part (Fin.last m)) (i : Fin (m + 1)) :
    ((∏ r : Fin m, kStep r : ℕ) : ℤ) • s₀ ∈
      AddSubgroup.closure (S_part i : Set (Fin n → ℤ)) := by
  have hi_le : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  have hpart := partial_prod_nsmul_mem_closure hstep hs₀ (m - i.val) i (by omega)
  let p_i : ℕ := ∏ r ∈ Finset.univ.filter (fun r : Fin m ↦ i.val ≤ r.val), kStep r
  have hdvd : p_i ∣ ∏ r : Fin m, kStep r :=
    Finset.prod_dvd_prod_of_subset _ _ kStep (Finset.subset_univ _)
  obtain ⟨q, hq⟩ := hdvd
  rw [natCast_zsmul, hq, mul_nsmul]
  exact AddSubgroup.nsmul_mem _ hpart q

end PartitionDilationHelpers

section ShiftedCoreInduction

private def shiftedCoreSet {n n_i : ℕ}
    (reg_i : addFreePart Bool (Fin n → ℤ) → GenIntRect n_i)
    (tOf_i : addFreePart Bool (Fin n → ℤ) → (Fin n_i → ℤ)) :
    Set (addFreePart Bool (Fin n → ℤ)) :=
  {x | (0 : Fin n_i → ℤ) ∈ rectCoreOpt (reg_i x) (tOf_i x)}

private lemma isClopen_shiftedCoreSet {n n_i : ℕ}
    {reg_i : addFreePart Bool (Fin n → ℤ) → GenIntRect n_i}
    {tOf_i : addFreePart Bool (Fin n → ℤ) → (Fin n_i → ℤ)}
    (hreg_lc : IsLocallyConstant reg_i) (ht_lc : IsLocallyConstant tOf_i) :
    IsClopen (shiftedCoreSet reg_i tOf_i) := by
  classical
  let f : addFreePart Bool (Fin n → ℤ) → Bool := fun x ↦
    decide ((0 : Fin n_i → ℤ) ∈ rectCoreOpt (reg_i x) (tOf_i x))
  have hf_lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open] at hreg_lc ht_lc ⊢
    intro x
    obtain ⟨U, hUo, hxU, hUf⟩ := hreg_lc x
    obtain ⟨V, hVo, hxV, hVf⟩ := ht_lc x
    refine ⟨U ∩ V, hUo.inter hVo, ⟨hxU, hxV⟩, fun y hy ↦ ?_⟩
    dsimp only [f]
    rw [hUf y hy.1, hVf y hy.2]
  have heq : shiftedCoreSet reg_i tOf_i = f ⁻¹' {true} := by
    ext x
    simp [shiftedCoreSet, f]
  rw [heq]
  exact (isClopen_discrete {true}).preimage hf_lc.continuous

private lemma int_le_of_natAbs_le {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B) :
    -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ) := by
  have h1 : (z.natAbs : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr h
  have h2 : |z| = (z.natAbs : ℤ) := (Int.natCast_natAbs z).symm
  omega

private lemma shiftedCoreSet_sep {n n_i k B : ℕ}
    {e_i : Fin n_i → (Fin n → ℤ)}
    {reg_i : addFreePart Bool (Fin n → ℤ) → GenIntRect n_i}
    {tOf_i : addFreePart Bool (Fin n → ℤ) → (Fin n_i → ℤ)}
    (hreg_side : ∀ x l, (reg_i x).sideLen l = 4 * k + 2 ∨ (reg_i x).sideLen l = 4 * k + 3)
    (hreg_shift : ∀ x, ∀ g ∈ (reg_i x).toSet,
      (reg_i (freeShift (linIndepVecHom e_i g) x)).lower = (reg_i x).lower - g ∧
      (reg_i (freeShift (linIndepVecHom e_i g) x)).upper = (reg_i x).upper - g)
    (ht_shift : ∀ x, ∀ g ∈ (reg_i x).toSet,
      tOf_i (freeShift (linIndepVecHom e_i g) x) = tOf_i x)
    (ht_bound : ∀ x, (∀ l, (reg_i x).sideLen l = 4 * k + 2) →
      ∀ l, (tOf_i x l).natAbs ≤ B)
    (hBk : B ≤ k)
    {p : addFreePart Bool (Fin n → ℤ)} (hp : p ∈ shiftedCoreSet reg_i tOf_i)
    {Δ : Fin n_i → ℤ} (hΔ_norm : intVecSupNorm Δ ≤ B)
    (hq : freeShift (linIndepVecHom e_i Δ) p ∈ shiftedCoreSet reg_i tOf_i) :
    intVecSupNorm Δ ≤ 2 := by
  have hside_p : ∀ l, (reg_i p).sideLen l = 4 * k + 2 := fun l ↦ by
    have hdvd : 2 ∣ (reg_i p).sideLen l := (mem_rectCoreOpt.mp hp l).1
    rcases hreg_side p l with h | h
    · exact h
    · exfalso; omega
  have hΔ_mem : Δ ∈ (reg_i p).toSet := by
    intro l
    have hpl := mem_rectCoreOpt.mp hp l
    have hside := hside_p l
    have hup := (reg_i p).natCast_sideLen l
    have ht_b := int_le_of_natAbs_le (ht_bound p hside_p l)
    have hΔ_b := int_le_of_natAbs_le ((natAbs_le_intVecSupNorm Δ l).trans hΔ_norm)
    simp only [Pi.zero_apply] at hpl
    rw [hside] at hpl hup
    omega
  let q := freeShift (linIndepVecHom e_i Δ) p
  obtain ⟨hlo, hhi⟩ := hreg_shift p Δ hΔ_mem
  have ht_q : tOf_i q = tOf_i p := ht_shift p Δ hΔ_mem
  have hside_q : ∀ l, (reg_i q).sideLen l = (reg_i p).sideLen l := fun l ↦ by
    rw [GenIntRect.sideLen_def, GenIntRect.sideLen_def, congr_fun hhi l, congr_fun hlo l]
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  rw [intVecSupNorm_le_iff]
  intro l
  have hpl := mem_rectCoreOpt.mp hp l
  have hql := mem_rectCoreOpt.mp hq l
  simp only [Pi.zero_apply] at hpl hql
  rw [hside_q l, congr_fun hlo l, congr_fun ht_q l] at hql
  simp only [Pi.sub_apply] at hql
  have hΔ_le : -2 ≤ Δ l ∧ Δ l ≤ 2 := by omega
  omega

private def unshiftedCoreOrbit {n n_i : ℕ}
    (e_i : Fin n_i → (Fin n → ℤ))
    (reg_i : addFreePart Bool (Fin n → ℤ) → GenIntRect n_i)
    (x : addFreePart Bool (Fin n → ℤ)) : Set (addFreePart Bool (Fin n → ℤ)) :=
  {z | ∃ g ∈ (rectCore (reg_i x)).toSet, freeShift (linIndepVecHom e_i g) x = z}

private lemma unshiftedCoreOrbit_shift {n n_i : ℕ}
    {e_i : Fin n_i → (Fin n → ℤ)}
    {reg_i : addFreePart Bool (Fin n → ℤ) → GenIntRect n_i}
    (hreg_shift : ∀ x, ∀ g ∈ (reg_i x).toSet,
      (reg_i (freeShift (linIndepVecHom e_i g) x)).lower = (reg_i x).lower - g ∧
      (reg_i (freeShift (linIndepVecHom e_i g) x)).upper = (reg_i x).upper - g)
    {x : addFreePart Bool (Fin n → ℤ)} {g : Fin n_i → ℤ} (hg : g ∈ (reg_i x).toSet) :
    unshiftedCoreOrbit e_i reg_i (freeShift (linIndepVecHom e_i g) x) =
      unshiftedCoreOrbit e_i reg_i x := by
  let y := freeShift (linIndepVecHom e_i g) x
  obtain ⟨hlo, hhi⟩ := hreg_shift x g hg
  have hside : ∀ l, (reg_i y).sideLen l = (reg_i x).sideLen l := fun l ↦ by
    rw [GenIntRect.sideLen_def, GenIntRect.sideLen_def, congr_fun hhi l, congr_fun hlo l]
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  have hcore : ∀ h : Fin n_i → ℤ,
      h ∈ (rectCore (reg_i y)).toSet ↔ h + g ∈ (rectCore (reg_i x)).toSet := fun h ↦ by
    simp only [GenIntRect.mem_toSet, rectCore_lower, rectCore_upper, Pi.add_apply]
    refine forall_congr' fun l ↦ ?_
    rw [hside l, congr_fun hlo l]
    simp only [Pi.sub_apply]
    omega
  ext z
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h + g, (hcore h).mp hh, ?_⟩
    rw [map_add, freeShift_add]
  · rintro ⟨h', hh', rfl⟩
    refine ⟨h' - g, (hcore (h' - g)).mpr (by simpa [sub_add_cancel] using hh'), ?_⟩
    rw [← freeShift_add, ← map_add, sub_add_cancel]

private lemma exists_shiftedCore_step {n m n_i α γ k : ℕ}
    (hn_i : n_i ≤ n) (hk : k = α * γ + 2)
    {e_i : Fin n_i → (Fin n → ℤ)}
    {reg_i : addFreePart Bool (Fin n → ℤ) → GenIntRect n_i}
    (hreg_lc : IsLocallyConstant reg_i)
    (hreg_shift : ∀ x, ∀ g ∈ (reg_i x).toSet,
      (reg_i (freeShift (linIndepVecHom e_i g) x)).lower = (reg_i x).lower - g ∧
      (reg_i (freeShift (linIndepVecHom e_i g) x)).upper = (reg_i x).upper - g)
    {sVec : Fin n → ℤ} {aCoord_i : Fin n_i → ℤ}
    (haCoord_hom : linIndepVecHom e_i aCoord_i = sVec)
    (haCoord_even : ∀ l, Even (aCoord_i l))
    (haCoord_norm : intVecSupNorm aCoord_i ≤ γ)
    {J : Type*} [Fintype J] (hJ_card : Fintype.card J ≤ m)
    {K_tail : J → Set (addFreePart Bool (Fin n → ℤ))}
    (hK_clop : ∀ j : J, IsClopen (K_tail j))
    (hK_sep : ∀ j : J, ∀ p ∈ K_tail j, ∀ a₁ a₂ : Fin (α + 1), a₁ ≠ a₂ →
      freeShift (((a₂.val : ℤ) - (a₁.val : ℤ)) • sVec) p ∉ K_tail j)
    (hα : α = 3 ^ n * m) :
    ∃ tOf_i : addFreePart Bool (Fin n → ℤ) → (Fin n_i → ℤ),
      IsLocallyConstant tOf_i ∧
      (∀ x, ∀ g ∈ (reg_i x).toSet,
        tOf_i (freeShift (linIndepVecHom e_i g) x) = tOf_i x) ∧
      (∀ x, (∀ l, (reg_i x).sideLen l = 4 * k + 2) →
        (k = 0 ∧ tOf_i x = 0) ∨
        (1 ≤ k ∧ (∀ l, -(2 * (k : ℤ) - 2) ≤ tOf_i x l ∧ tOf_i x l ≤ 2 * (k : ℤ) - 2) ∧
          ∀ l, Even (tOf_i x l))) ∧
      (∀ x, (∀ l, (reg_i x).sideLen l = 4 * k + 2) →
        ∀ l, (tOf_i x l).natAbs ≤ α * γ) ∧
      IsClopen (shiftedCoreSet reg_i tOf_i) ∧
      (∀ j : J, shiftedCoreSet reg_i tOf_i ∩ K_tail j = ∅) := by
  classical
  let goodShift : addFreePart Bool (Fin n → ℤ) → ℕ → Prop := fun x a ↦
    ∀ z ∈ unshiftedCoreOrbit e_i reg_i x, ∀ j : J,
      freeShift ((a : ℤ) • sVec) z ∉ K_tail j
  have hex_good : ∀ x : addFreePart Bool (Fin n → ℤ), ∃ a ≤ α, goodShift x a := by
    intro x
    by_contra hnone
    push Not at hnone
    have hpick : ∀ a : Fin (α + 1),
        ∃ p : (rectCore (reg_i x)).toFinset × J,
          freeShift ((a.val : ℤ) • sVec)
            (freeShift (linIndepVecHom e_i p.1.1) x) ∈ K_tail p.2 := by
      intro a
      have hnot := hnone a.val (Nat.lt_succ_iff.mp a.isLt)
      dsimp only [goodShift, unshiftedCoreOrbit] at hnot
      push Not at hnot
      obtain ⟨z, ⟨g, hg, rfl⟩, j, hj⟩ := hnot
      rw [← GenIntRect.coe_toFinset (rectCore (reg_i x))] at hg
      exact ⟨(⟨g, hg⟩, j), hj⟩
    let φ : Fin (α + 1) → (rectCore (reg_i x)).toFinset × J := fun a ↦ (hpick a).choose
    have hcore_card : (rectCore (reg_i x)).toFinset.card = 3 ^ n_i := by
      rw [GenIntRect.card_toFinset]
      have hsc : ∀ l : Fin n_i, (rectCore (reg_i x)).sideCard l = 3 := fun l ↦ by
        rw [GenIntRect.sideCard_eq_sideLen_add_one, rectCore_sideLen]
      rw [Finset.prod_congr rfl fun l _ ↦ hsc l, Finset.prod_const, Finset.card_fin]
    have hcard_lt :
        Fintype.card ((rectCore (reg_i x)).toFinset × J) < Fintype.card (Fin (α + 1)) := by
      rw [Fintype.card_prod, Fintype.card_coe, hcore_card, Fintype.card_fin]
      have hpow : 3 ^ n_i ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn_i
      have hmul : 3 ^ n_i * Fintype.card J ≤ 3 ^ n * m := Nat.mul_le_mul hpow hJ_card
      omega
    obtain ⟨a₁, a₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
    have h1 := (hpick a₁).choose_spec
    have h2 := (hpick a₂).choose_spec
    change freeShift ((a₁.val : ℤ) • sVec)
      (freeShift (linIndepVecHom e_i (φ a₁).1.1) x) ∈ K_tail (φ a₁).2 at h1
    change freeShift ((a₂.val : ℤ) • sVec)
      (freeShift (linIndepVecHom e_i (φ a₂).1.1) x) ∈ K_tail (φ a₂).2 at h2
    rw [heq] at h1
    have hshift_pq :
        freeShift (((a₂.val : ℤ) - (a₁.val : ℤ)) • sVec)
          (freeShift ((a₁.val : ℤ) • sVec)
            (freeShift (linIndepVecHom e_i (φ a₂).1.1) x)) =
          freeShift ((a₂.val : ℤ) • sVec)
            (freeShift (linIndepVecHom e_i (φ a₂).1.1) x) := by
      rw [← freeShift_add, ← add_zsmul, sub_add_cancel]
    rw [← hshift_pq] at h2
    exact hK_sep (φ a₂).2 _ h1 a₁ a₂ hne h2
  have hex_nat : ∀ x : addFreePart Bool (Fin n → ℤ), ∃ a : ℕ, goodShift x a := fun x ↦
    let ⟨a, _, ha⟩ := hex_good x
    ⟨a, ha⟩
  let aOf : addFreePart Bool (Fin n → ℤ) → ℕ := fun x ↦ Nat.find (hex_nat x)
  have haOf_le : ∀ x, aOf x ≤ α := fun x ↦ by
    obtain ⟨a, ha_le, ha_good⟩ := hex_good x
    exact (Nat.find_le ha_good).trans ha_le
  have haOf_spec : ∀ x, goodShift x (aOf x) := fun x ↦ Nat.find_spec (hex_nat x)
  have haOf_lc : IsLocallyConstant aOf := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    let R := reg_i x
    obtain ⟨U₀, hU₀_open, hxU₀, hU₀_const⟩ :=
      (IsLocallyConstant.iff_exists_open reg_i).mp hreg_lc x
    let W : ℕ → Set (addFreePart Bool (Fin n → ℤ)) := fun a ↦
      {z | ∀ g ∈ (rectCore R).toFinset, ∀ j : J,
        freeShift ((a : ℤ) • sVec + linIndepVecHom e_i g) z ∉ K_tail j}
    have hW_clop : ∀ a, IsClopen (W a) := fun a ↦ by
      have hWeq : W a =
          ⋂ g ∈ (rectCore R).toFinset, ⋂ j : J,
            (freeShift ((a : ℤ) • sVec + linIndepVecHom e_i g)) ⁻¹' (K_tail j)ᶜ := by
        ext z
        simp only [W, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
      rw [hWeq]
      refine (rectCore R).toFinset.finite_toSet.isClopen_biInter fun g _ ↦ ?_
      exact isClopen_iInter_of_finite fun j ↦
        (hK_clop j).compl.preimage (continuous_freeShift _)
    have hW_iff : ∀ z ∈ U₀, ∀ a, goodShift z a ↔ z ∈ W a := fun z hz a ↦ by
      have hRz : reg_i z = R := hU₀_const z hz
      simp only [goodShift, W, unshiftedCoreOrbit, hRz, Set.mem_ofPred_eq]
      constructor
      · intro h g hg j
        rw [freeShift_add]
        have hg' : g ∈ (rectCore R).toSet := by
          rw [← GenIntRect.coe_toFinset (rectCore R)]
          exact hg
        exact h _ ⟨g, hg', rfl⟩ j
      · rintro h _ ⟨g, hg, rfl⟩ j
        rw [← freeShift_add]
        have hg' : g ∈ (rectCore R).toFinset := by
          rw [← GenIntRect.coe_toFinset (rectCore R)] at hg
          exact hg
        exact h g hg' j
    let a₀ := aOf x
    have hxW : x ∈ W a₀ := (hW_iff x hxU₀ a₀).mp (haOf_spec x)
    have hxNot : ∀ a ∈ Finset.range a₀, x ∈ (W a)ᶜ := fun a ha ↦ by
      rw [Set.mem_compl_iff, ← hW_iff x hxU₀ a]
      exact Nat.find_min (hex_nat x) (Finset.mem_range.mp ha)
    let U : Set (addFreePart Bool (Fin n → ℤ)) :=
      U₀ ∩ W a₀ ∩ ⋂ a ∈ Finset.range a₀, (W a)ᶜ
    have hU_open : IsOpen U :=
      (hU₀_open.inter (hW_clop a₀).isOpen).inter
        ((Finset.range a₀).finite_toSet.isOpen_biInter fun a _ ↦
          (hW_clop a).compl.isOpen)
    have hxU : x ∈ U := ⟨⟨hxU₀, hxW⟩, Set.mem_iInter₂.mpr hxNot⟩
    refine ⟨U, hU_open, hxU, fun z ⟨⟨hzU₀, hzW⟩, hzNot⟩ ↦ ?_⟩
    change aOf z = a₀
    rw [Nat.find_eq_iff]
    refine ⟨(hW_iff z hzU₀ a₀).mpr hzW, fun a ha ↦ ?_⟩
    rw [hW_iff z hzU₀ a]
    exact Set.mem_iInter₂.mp hzNot a (Finset.mem_range.mpr ha)
  have haOf_shift : ∀ x, ∀ g ∈ (reg_i x).toSet,
      aOf (freeShift (linIndepVecHom e_i g) x) = aOf x := fun x g hg ↦ by
    have horb := unshiftedCoreOrbit_shift hreg_shift hg
    have hgood : ∀ a, goodShift (freeShift (linIndepVecHom e_i g) x) a ↔ goodShift x a :=
      fun a ↦ by simp only [goodShift, horb]
    dsimp only [aOf]
    exact Nat.find_congr' (fun {a} ↦ hgood a)
  let tOf_i : addFreePart Bool (Fin n → ℤ) → (Fin n_i → ℤ) :=
    fun x ↦ (aOf x : ℤ) • aCoord_i
  have ht_lc : IsLocallyConstant tOf_i := haOf_lc.comp (fun a ↦ (a : ℤ) • aCoord_i)
  have ht_shift : ∀ x, ∀ g ∈ (reg_i x).toSet,
      tOf_i (freeShift (linIndepVecHom e_i g) x) = tOf_i x := fun x g hg ↦ by
    dsimp only [tOf_i]
    rw [haOf_shift x g hg]
  have ht_bound : ∀ x l, (tOf_i x l).natAbs ≤ α * γ := fun x l ↦ by
    dsimp only [tOf_i]
    rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (haOf_le x) ((natAbs_le_intVecSupNorm aCoord_i l).trans haCoord_norm)
  have ht_spec : ∀ x, (∀ l, (reg_i x).sideLen l = 4 * k + 2) →
      (k = 0 ∧ tOf_i x = 0) ∨
      (1 ≤ k ∧ (∀ l, -(2 * (k : ℤ) - 2) ≤ tOf_i x l ∧ tOf_i x l ≤ 2 * (k : ℤ) - 2) ∧
        ∀ l, Even (tOf_i x l)) := fun x _ ↦ by
    refine Or.inr ⟨by omega, fun l ↦ ?_, fun l ↦ ?_⟩
    · have hle := int_le_of_natAbs_le (ht_bound x l)
      omega
    · dsimp only [tOf_i]
      rw [Pi.smul_apply, smul_eq_mul]
      exact (haCoord_even l).mul_left _
  refine ⟨tOf_i, ht_lc, ht_shift, ht_spec, fun x _ ↦ ht_bound x,
    isClopen_shiftedCoreSet hreg_lc ht_lc, fun j ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro y ⟨hy_core, hy_tail⟩
  have hneg_t_mem : -tOf_i y ∈ (rectCore (reg_i y)).toSet := by
    intro l
    have hyl := mem_rectCoreOpt.mp hy_core l
    simp only [Pi.zero_apply] at hyl
    simp only [rectCore_lower, rectCore_upper, Pi.neg_apply]
    omega
  let z₀ := freeShift (-((aOf y : ℤ) • sVec)) y
  have hz₀_orb : z₀ ∈ unshiftedCoreOrbit e_i reg_i y := by
    refine ⟨-tOf_i y, hneg_t_mem, ?_⟩
    dsimp only [tOf_i, z₀]
    rw [map_neg, map_zsmul, haCoord_hom]
  have hnot := haOf_spec y z₀ hz₀_orb j
  have hback : freeShift ((aOf y : ℤ) • sVec) z₀ = y := by
    dsimp only [z₀]
    exact freeShift_add_neg _ y
  rw [hback] at hnot
  exact hnot hy_tail

private lemma exists_shiftedCore_family {n m α γ k : ℕ}
    (hk : k = α * γ + 2)
    (nPart : Fin (m + 1) → ℕ) (hnPart : ∀ i, nPart i ≤ n)
    (e : ∀ i : Fin (m + 1), Fin (nPart i) → (Fin n → ℤ))
    (reg : ∀ i : Fin (m + 1), addFreePart Bool (Fin n → ℤ) → GenIntRect (nPart i))
    (hreg_lc : ∀ i, IsLocallyConstant (reg i))
    (hreg_side : ∀ i x l,
      (reg i x).sideLen l = 4 * k + 2 ∨ (reg i x).sideLen l = 4 * k + 3)
    (hreg_shift : ∀ i x, ∀ g ∈ (reg i x).toSet,
      (reg i (freeShift (linIndepVecHom (e i) g) x)).lower = (reg i x).lower - g ∧
      (reg i (freeShift (linIndepVecHom (e i) g) x)).upper = (reg i x).upper - g)
    {sVec : Fin n → ℤ} (aCoord : ∀ i : Fin (m + 1), Fin (nPart i) → ℤ)
    (haCoord_hom : ∀ i, linIndepVecHom (e i) (aCoord i) = sVec)
    (haCoord_ne : ∀ i, aCoord i ≠ 0)
    (haCoord_even : ∀ i l, Even (aCoord i l))
    (haCoord_three : ∀ i l, (3 : ℤ) ∣ aCoord i l)
    (haCoord_norm : ∀ i, intVecSupNorm (aCoord i) ≤ γ)
    (hα : α = 3 ^ n * m) :
    ∃ tOf : ∀ i : Fin (m + 1), addFreePart Bool (Fin n → ℤ) → (Fin (nPart i) → ℤ),
      (∀ i, IsLocallyConstant (tOf i)) ∧
      (∀ i x, ∀ g ∈ (reg i x).toSet,
        tOf i (freeShift (linIndepVecHom (e i) g) x) = tOf i x) ∧
      (∀ i x, (∀ l, (reg i x).sideLen l = 4 * k + 2) →
        (k = 0 ∧ tOf i x = 0) ∨
        (1 ≤ k ∧ (∀ l, -(2 * (k : ℤ) - 2) ≤ tOf i x l ∧ tOf i x l ≤ 2 * (k : ℤ) - 2) ∧
          ∀ l, Even (tOf i x l))) ∧
      (∀ i j : Fin (m + 1), i ≠ j →
        shiftedCoreSet (reg i) (tOf i) ∩ shiftedCoreSet (reg j) (tOf j) = ∅) := by
  classical
  let Invariant (d : ℕ)
      (tOf : ∀ i : Fin (m + 1), addFreePart Bool (Fin n → ℤ) → (Fin (nPart i) → ℤ)) : Prop :=
    (∀ i, m < i.val + d → IsLocallyConstant (tOf i)) ∧
    (∀ i, m < i.val + d → ∀ x, ∀ g ∈ (reg i x).toSet,
      tOf i (freeShift (linIndepVecHom (e i) g) x) = tOf i x) ∧
    (∀ i, m < i.val + d → ∀ x, (∀ l, (reg i x).sideLen l = 4 * k + 2) →
      (k = 0 ∧ tOf i x = 0) ∨
      (1 ≤ k ∧ (∀ l, -(2 * (k : ℤ) - 2) ≤ tOf i x l ∧ tOf i x l ≤ 2 * (k : ℤ) - 2) ∧
        ∀ l, Even (tOf i x l))) ∧
    (∀ i, m < i.val + d → ∀ x, (∀ l, (reg i x).sideLen l = 4 * k + 2) →
      ∀ l, (tOf i x l).natAbs ≤ α * γ) ∧
    (∀ i, m < i.val + d → IsClopen (shiftedCoreSet (reg i) (tOf i))) ∧
    (∀ i j : Fin (m + 1), m < i.val + d → i < j →
      shiftedCoreSet (reg i) (tOf i) ∩ shiftedCoreSet (reg j) (tOf j) = ∅)
  have hbuild : ∀ d : ℕ, ∃ tOf, Invariant d tOf := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun _ _ ↦ 0, ?_⟩
      refine ⟨fun i hi ↦ False.elim (by omega), fun i hi ↦ False.elim (by omega),
        fun i hi ↦ False.elim (by omega), fun i hi ↦ False.elim (by omega),
        fun i hi ↦ False.elim (by omega), fun i _ hi ↦ False.elim (by omega)⟩
    | succ d ih =>
      obtain ⟨tOld, h_lc, h_sh, h_sp, h_bd, h_cl, h_dj⟩ := ih
      by_cases hdone : m < d
      · refine ⟨tOld, fun i _ ↦ h_lc i (by omega), fun i _ ↦ h_sh i (by omega),
          fun i _ ↦ h_sp i (by omega), fun i _ ↦ h_bd i (by omega),
          fun i _ ↦ h_cl i (by omega), fun i j _ hij ↦ h_dj i j (by omega) hij⟩
      · have hd_le : d ≤ m := by omega
        let i₀ : Fin (m + 1) := ⟨m - d, by omega⟩
        let J := {j : Fin (m + 1) // i₀ < j}
        have hJ_card : Fintype.card J ≤ m := by
          let f : J → Fin m := fun j ↦ ⟨j.1.val - 1, by
            have hlt : i₀.val < j.1.val := j.2
            have hle := Nat.lt_succ_iff.mp j.1.isLt
            omega⟩
          have hinj : Function.Injective f := by
            rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
            have hlt₁ : i₀.val < j₁.val := hj₁
            have hlt₂ : i₀.val < j₂.val := hj₂
            have hval : (f ⟨j₁, hj₁⟩).val = (f ⟨j₂, hj₂⟩).val := congrArg Fin.val heq
            dsimp only [f] at hval
            exact Subtype.ext (Fin.ext (show j₁.val = j₂.val by omega))
          simpa using Fintype.card_le_of_injective f hinj
        let K_tail : J → Set (addFreePart Bool (Fin n → ℤ)) :=
          fun j ↦ shiftedCoreSet (reg j.1) (tOld j.1)
        have hK_clop : ∀ j : J, IsClopen (K_tail j) := fun j ↦
          h_cl j.1 (by have hlt : i₀.val < j.1.val := j.2; dsimp [i₀] at hlt; omega)
        have hK_sep : ∀ j : J, ∀ p ∈ K_tail j, ∀ a₁ a₂ : Fin (α + 1), a₁ ≠ a₂ →
            freeShift (((a₂.val : ℤ) - (a₁.val : ℤ)) • sVec) p ∉ K_tail j := by
          intro j p hp a₁ a₂ hne hq
          have hj_gt : m < j.1.val + d := by
            have hlt : i₀.val < j.1.val := j.2; dsimp [i₀] at hlt; omega
          let cDiff : ℤ := (a₂.val : ℤ) - (a₁.val : ℤ)
          let Δ : Fin (nPart j.1) → ℤ := cDiff • aCoord j.1
          have hcDiff_ne : cDiff ≠ 0 := fun hz ↦ hne (Fin.ext (by omega))
          have hΔ_hom : linIndepVecHom (e j.1) Δ = cDiff • sVec := by
            dsimp only [Δ]
            rw [map_zsmul, haCoord_hom j.1]
          have hΔ_norm : intVecSupNorm Δ ≤ α * γ := by
            rw [intVecSupNorm_le_iff]
            intro l
            have hc_abs : cDiff.natAbs ≤ α := by
              have h1 : a₁.val ≤ α := Nat.lt_succ_iff.mp a₁.isLt
              have h2 : a₂.val ≤ α := Nat.lt_succ_iff.mp a₂.isLt
              dsimp only [cDiff]
              omega
            have ha_abs : (aCoord j.1 l).natAbs ≤ γ :=
              (natAbs_le_intVecSupNorm (aCoord j.1) l).trans (haCoord_norm j.1)
            dsimp only [Δ]
            rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
            exact Nat.mul_le_mul hc_abs ha_abs
          have hq' : freeShift (linIndepVecHom (e j.1) Δ) p ∈
              shiftedCoreSet (reg j.1) (tOld j.1) := by
            rw [hΔ_hom]
            exact hq
          have hle2 : intVecSupNorm Δ ≤ 2 :=
            shiftedCoreSet_sep (hreg_side j.1) (hreg_shift j.1) (h_sh j.1 hj_gt)
              (h_bd j.1 hj_gt) (by omega) hp hΔ_norm hq'
          have hΔ_ne : Δ ≠ 0 := by
            intro h0
            have h0c : ∃ l, aCoord j.1 l ≠ 0 := by
              by_contra hall
              push Not at hall
              exact haCoord_ne j.1 (funext hall)
            obtain ⟨l, hl⟩ := h0c
            have hl0 := congr_fun h0 l
            dsimp only [Δ, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl0
            exact (mul_ne_zero hcDiff_ne hl) hl0
          have h0c : ∃ l, Δ l ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hΔ_ne (funext hall)
          obtain ⟨l, hl_ne⟩ := h0c
          have hl_abs : (Δ l).natAbs ≤ 2 := (natAbs_le_intVecSupNorm Δ l).trans hle2
          obtain ⟨q3, hq3⟩ := haCoord_three j.1 l
          have hΔ_eq : Δ l = 3 * (cDiff * q3) := by
            dsimp only [Δ, Pi.smul_apply, smul_eq_mul]
            rw [hq3]
            ring
          omega
        obtain ⟨tNew, ht_lc, ht_sh, ht_sp, ht_bd, ht_cl, ht_dj⟩ :=
          exists_shiftedCore_step (hnPart i₀) hk (hreg_lc i₀) (hreg_shift i₀)
            (haCoord_hom i₀) (haCoord_even i₀) (haCoord_norm i₀) hJ_card hK_clop hK_sep hα
        let tNext : ∀ i : Fin (m + 1), addFreePart Bool (Fin n → ℤ) → (Fin (nPart i) → ℤ) :=
          fun i ↦ if h : i = i₀ then h ▸ tNew else tOld i
        have htNext_i₀ : tNext i₀ = tNew := by simp [tNext]
        have htNext_ne : ∀ {i}, i ≠ i₀ → tNext i = tOld i := fun {i} hne ↦ by
          simp [tNext, hne]
        refine ⟨tNext, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases heq : i = i₀
          · subst heq; rw [htNext_i₀]; exact ht_lc
          · rw [htNext_ne heq]
            refine h_lc i ?_
            have hval : i.val ≠ i₀.val := fun h ↦ heq (Fin.ext h)
            dsimp [i₀] at hval; omega
        · intro i hi
          by_cases heq : i = i₀
          · subst heq; rw [htNext_i₀]; exact ht_sh
          · rw [htNext_ne heq]
            refine h_sh i ?_
            have hval : i.val ≠ i₀.val := fun h ↦ heq (Fin.ext h)
            dsimp [i₀] at hval; omega
        · intro i hi
          by_cases heq : i = i₀
          · subst heq; rw [htNext_i₀]; exact ht_sp
          · rw [htNext_ne heq]
            refine h_sp i ?_
            have hval : i.val ≠ i₀.val := fun h ↦ heq (Fin.ext h)
            dsimp [i₀] at hval; omega
        · intro i hi
          by_cases heq : i = i₀
          · subst heq; rw [htNext_i₀]; exact ht_bd
          · rw [htNext_ne heq]
            refine h_bd i ?_
            have hval : i.val ≠ i₀.val := fun h ↦ heq (Fin.ext h)
            dsimp [i₀] at hval; omega
        · intro i hi
          by_cases heq : i = i₀
          · subst heq; rw [htNext_i₀]; exact ht_cl
          · rw [htNext_ne heq]
            refine h_cl i ?_
            have hval : i.val ≠ i₀.val := fun h ↦ heq (Fin.ext h)
            dsimp [i₀] at hval; omega
        · intro i j hi hij
          have hj_ne : j ≠ i₀ := by
            intro hji
            subst hji
            have hlt : i.val < i₀.val := hij
            dsimp [i₀] at hlt; omega
          rw [htNext_ne hj_ne]
          by_cases heq : i = i₀
          · subst heq; rw [htNext_i₀]; exact ht_dj ⟨j, hij⟩
          · rw [htNext_ne heq]
            refine h_dj i j ?_ hij
            have hval : i.val ≠ i₀.val := fun h ↦ heq (Fin.ext h)
            dsimp [i₀] at hval; omega
  obtain ⟨tOf, h_lc, h_sh, h_sp, _, _, h_dj⟩ := hbuild (m + 1)
  have hall : ∀ i : Fin (m + 1), m < i.val + (m + 1) := fun _ ↦ by omega
  refine ⟨tOf, fun i ↦ h_lc i (hall i), fun i ↦ h_sh i (hall i), fun i ↦ h_sp i (hall i),
    fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h_dj i j (hall i) hlt
  · rw [Set.inter_comm]
    exact h_dj j i (hall j) hgt

end ShiftedCoreInduction

section MainTheoremProof

private lemma exists_continuousProperEdgeColoring_case_zero {n : ℕ}
    (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hLin : AddSubgroup.IsLinIndepSymm (S : Set (Fin n → ℤ))) (hcard : S.card = 2 * n) :
    ∃ c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling (Fin (S.card + 1)),
      IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c := by
  obtain ⟨_, _, c₀, _, _, _, _, _, _, _, _, _, _, hc₀, _⟩ :=
    exists_continuous_rect_coloring_linIndep hSymm h0 hLin hcard 0
  let eCol : RectColor n ≃ Fin (S.card + 1) :=
    Fintype.equivFinOfCardEq (by rw [card_rectColor, hcard])
  exact ⟨c₀.compRight eCol,
    hc₀.compRight_of_injective continuous_of_discreteTopology eCol.injective⟩

private lemma exists_continuousProperEdgeColoring_case_succ {n m : ℕ}
    (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (S_part : Fin (m + 1) → Finset (Fin n → ℤ))
    (hPsymm : ∀ i, ∀ s ∈ S_part i, -s ∈ S_part i)
    (hPne : ∀ i, (S_part i).Nonempty)
    (hPind : ∀ i, AddSubgroup.IsLinIndepSymm (S_part i : Set (Fin n → ℤ)))
    (hPdisj : Pairwise fun i j ↦ Disjoint (S_part i) (S_part j))
    (hPunion : Finset.univ.biUnion S_part = S)
    (hPstep : ∀ r : Fin m, ∃ k_r : ℕ, 0 < k_r ∧
      ∀ s ∈ S_part r.succ, k_r • s ∈ AddSubgroup.closure (S_part r.castSucc : Set (Fin n → ℤ))) :
    ∃ c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling (Fin (S.card + 1)),
      IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c := by
  classical
  have hP0 : ∀ i, (0 : Fin n → ℤ) ∉ S_part i := fun i hmem ↦
    h0 (hPunion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
  have hbasis : ∀ i : Fin (m + 1),
      ∃ n_i : ℕ, 1 ≤ n_i ∧ n_i ≤ n ∧ ∃ e_i : Fin n_i → (Fin n → ℤ),
        Function.Injective e_i ∧ (∀ l : Fin n_i, e_i l ∈ S_part i) ∧
        (∀ s : Fin n → ℤ, s ∈ S_part i ↔ ∃ l : Fin n_i, s = e_i l ∨ s = -e_i l) ∧
        (S_part i).card = 2 * n_i ∧
        Function.Injective (linIndepVecHom e_i) ∧
        (AddSubgroup.closure (S_part i : Set (Fin n → ℤ)) : Set (Fin n → ℤ)) =
          Set.range (linIndepVecHom e_i) := fun i ↦ by
    obtain ⟨n_i, hn_le, e_i, he_inj, he_mem, hS_iff, hcard, hhom_inj, hrange⟩ :=
      exists_basis_of_isLinIndepSymm (hPsymm i) (hP0 i) (hPind i)
    have hn_pos : 1 ≤ n_i := by
      have hpos : 0 < (S_part i).card := (hPne i).card_pos
      omega
    exact ⟨n_i, hn_pos, hn_le, e_i, he_inj, he_mem, hS_iff, hcard, hhom_inj, hrange⟩
  let nPart : Fin (m + 1) → ℕ := fun i ↦ (hbasis i).choose
  have hnPart_pos : ∀ i, 1 ≤ nPart i := fun i ↦ (hbasis i).choose_spec.1
  have hnPart_le : ∀ i, nPart i ≤ n := fun i ↦ (hbasis i).choose_spec.2.1
  let e : ∀ i : Fin (m + 1), Fin (nPart i) → (Fin n → ℤ) :=
    fun i ↦ (hbasis i).choose_spec.2.2.choose
  have hS_iff : ∀ i s, s ∈ S_part i ↔ ∃ l : Fin (nPart i), s = e i l ∨ s = -e i l :=
    fun i ↦ (hbasis i).choose_spec.2.2.choose_spec.2.2.1
  have hcard : ∀ i, (S_part i).card = 2 * nPart i :=
    fun i ↦ (hbasis i).choose_spec.2.2.choose_spec.2.2.2.1
  have hhom_inj : ∀ i, Function.Injective (linIndepVecHom (e i)) :=
    fun i ↦ (hbasis i).choose_spec.2.2.choose_spec.2.2.2.2.1
  have hrange : ∀ i,
      (AddSubgroup.closure (S_part i : Set (Fin n → ℤ)) : Set (Fin n → ℤ)) =
        Set.range (linIndepVecHom (e i)) :=
    fun i ↦ (hbasis i).choose_spec.2.2.choose_spec.2.2.2.2.2
  let kStep : Fin m → ℕ := fun r ↦ (hPstep r).choose
  have hkStep_pos : ∀ r : Fin m, 0 < kStep r := fun r ↦ (hPstep r).choose_spec.1
  have hkStep_mem : ∀ r : Fin m, ∀ s ∈ S_part r.succ,
      kStep r • s ∈ AddSubgroup.closure (S_part r.castSucc : Set (Fin n → ℤ)) :=
    fun r ↦ (hPstep r).choose_spec.2
  let s₀ : Fin n → ℤ := (hPne (Fin.last m)).choose
  have hs₀_mem : s₀ ∈ S_part (Fin.last m) := (hPne (Fin.last m)).choose_spec
  have hs₀_ne : s₀ ≠ 0 := fun h ↦ hP0 (Fin.last m) (h ▸ hs₀_mem)
  let β' : ℕ := ∏ r : Fin m, kStep r
  have hβ'_pos : 0 < β' := Finset.prod_pos fun r _ ↦ hkStep_pos r
  let β : ℕ := 6 * β'
  let sVec : Fin n → ℤ := (β : ℤ) • s₀
  have hsVec_ne : sVec ≠ 0 := by
    have hs₀_coord : ∃ r, s₀ r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hs₀_ne (funext hall)
    obtain ⟨r, hr⟩ := hs₀_coord
    intro h0s
    have h0r := congr_fun h0s r
    dsimp only [sVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0r
    have hβ_ne : (β : ℤ) ≠ 0 := by dsimp [β]; omega
    exact (mul_ne_zero hβ_ne hr) h0r
  have hc₀_ex : ∀ i : Fin (m + 1), ∃ c : Fin (nPart i) → ℤ,
      linIndepVecHom (e i) c = (β' : ℤ) • s₀ := fun i ↦ by
    have hmem := full_prod_zsmul_mem_closure hkStep_mem hs₀_mem i
    have hmem' : (β' : ℤ) • s₀ ∈ Set.range (linIndepVecHom (e i)) := by
      rw [← hrange i]
      exact hmem
    exact hmem'
  let c₀ : ∀ i : Fin (m + 1), Fin (nPart i) → ℤ := fun i ↦ (hc₀_ex i).choose
  let aCoord : ∀ i : Fin (m + 1), Fin (nPart i) → ℤ := fun i ↦ (6 : ℤ) • c₀ i
  have haCoord_hom : ∀ i, linIndepVecHom (e i) (aCoord i) = sVec := fun i ↦ by
    dsimp only [aCoord, sVec, β]
    rw [map_zsmul, (hc₀_ex i).choose_spec, Nat.cast_mul, mul_smul]
    rfl
  have haCoord_ne : ∀ i, aCoord i ≠ 0 := fun i h ↦ by
    have h1 := haCoord_hom i
    rw [h, map_zero] at h1
    exact hsVec_ne h1.symm
  have haCoord_even : ∀ i l, Even (aCoord i l) := fun i l ↦
    ⟨3 * c₀ i l, by dsimp [aCoord]; ring⟩
  have haCoord_three : ∀ i l, (3 : ℤ) ∣ aCoord i l := fun i l ↦
    ⟨2 * c₀ i l, by dsimp [aCoord]; ring⟩
  let α : ℕ := 3 ^ n * m
  let γ : ℕ := Finset.univ.sup (fun i : Fin (m + 1) ↦ intVecSupNorm (aCoord i))
  have haCoord_norm : ∀ i, intVecSupNorm (aCoord i) ≤ γ := fun i ↦
    Finset.le_sup (f := fun i : Fin (m + 1) ↦ intVecSupNorm (aCoord i)) (Finset.mem_univ i)
  let k : ℕ := α * γ + 2
  have hreg_ex : ∀ i : Fin (m + 1),
      ∃ reg_i : addFreePart Bool (Fin n → ℤ) → GenIntRect (nPart i),
        IsLocallyConstant reg_i ∧
        (∀ x l, (reg_i x).sideLen l = 4 * k + 2 ∨ (reg_i x).sideLen l = 4 * k + 3) ∧
        (∀ x, (0 : Fin (nPart i) → ℤ) ∈ (reg_i x).toSet) ∧
        (∀ x, ∀ g ∈ (reg_i x).toSet,
          (reg_i (freeShift (linIndepVecHom (e i) g) x)).lower = (reg_i x).lower - g ∧
          (reg_i (freeShift (linIndepVecHom (e i) g) x)).upper = (reg_i x).upper - g) := fun i ↦ by
    obtain ⟨reg_i, hlc, hside, hzero, hshift, _⟩ :=
      exists_clopen_subgroup_rect_region_map_sideLen (linIndepVecHom (e i)) (hhom_inj i)
        (4 * k + 2)
    exact ⟨reg_i, hlc, hside, hzero, hshift⟩
  let reg : ∀ i : Fin (m + 1), addFreePart Bool (Fin n → ℤ) → GenIntRect (nPart i) :=
    fun i ↦ (hreg_ex i).choose
  have hreg_lc : ∀ i, IsLocallyConstant (reg i) := fun i ↦ (hreg_ex i).choose_spec.1
  have hreg_side : ∀ i x l,
      (reg i x).sideLen l = 4 * k + 2 ∨ (reg i x).sideLen l = 4 * k + 3 :=
    fun i ↦ (hreg_ex i).choose_spec.2.1
  have hreg_zero : ∀ i x, (0 : Fin (nPart i) → ℤ) ∈ (reg i x).toSet :=
    fun i ↦ (hreg_ex i).choose_spec.2.2.1
  have hreg_shift : ∀ i x, ∀ g ∈ (reg i x).toSet,
      (reg i (freeShift (linIndepVecHom (e i) g) x)).lower = (reg i x).lower - g ∧
      (reg i (freeShift (linIndepVecHom (e i) g) x)).upper = (reg i x).upper - g :=
    fun i ↦ (hreg_ex i).choose_spec.2.2.2
  obtain ⟨tOf, ht_lc, ht_shift, ht_spec, hK_disj⟩ :=
    exists_shiftedCore_family rfl nPart hnPart_le e reg hreg_lc hreg_side hreg_shift aCoord
      haCoord_hom haCoord_ne haCoord_even haCoord_three haCoord_norm rfl
  let S_sub : Fin (m + 1) → Set (Fin n → ℤ) :=
    fun i ↦ {s | ∃ l : Fin (nPart i), s = e i l ∨ s = -e i l}
  have hS_sub_eq : ∀ i, S_sub i = (S_part i : Set (Fin n → ℤ)) := fun i ↦ by
    ext s
    exact (hS_iff i s).symm
  let G_sub : Fin (m + 1) → SimpleGraph (addFreePart Bool (Fin n → ℤ)) :=
    fun i ↦ schreierGraph (A := Bool) (S_sub i)
  let c_sub : ∀ i : Fin (m + 1), (G_sub i).EdgeLabeling (RectColor (nPart i)) := fun i ↦
    shiftedCoreColoringOfRegionMap (hnPart_pos i) k (e i) (hhom_inj i) (reg i)
      (hreg_side i) (hreg_zero i) (hreg_shift i) (tOf i) (ht_shift i) (ht_spec i)
  have hc_sub_spec : ∀ i : Fin (m + 1),
      IsContinuousProperEdgeColoring (G_sub i) (c_sub i) ∧
      (∀ x y (h : (G_sub i).Adj x y),
        (c_sub i).get x y h = coreSpecialColor (nPart i) →
          x ∈ shiftedCoreSet (reg i) (tOf i)) := fun i ↦ by
    have hsp := shiftedCoreColoringOfRegionMap_spec (hnPart_pos i) k (e i) (hhom_inj i)
      (reg i) (hreg_lc i) (hreg_side i) (hreg_zero i) (hreg_shift i) (tOf i) (ht_lc i)
      (ht_shift i) (ht_spec i)
    exact ⟨hsp.1, hsp.2.2.2⟩
  let G := schreierGraph (A := Bool) (S : Set (Fin n → ℤ))
  have hedge_ex : ∀ {x y : addFreePart Bool (Fin n → ℤ)},
      G.Adj x y → ∃ i : Fin (m + 1), (G_sub i).Adj x y := by
    intro x y hadj
    rcases (schreierGraph_adj_iff.mp hadj).2 with ⟨s, hs, h1 | h2⟩
    · have hs' : s ∈ S := hs
      rw [← hPunion, Finset.mem_biUnion] at hs'
      obtain ⟨i, _, hi⟩ := hs'
      refine ⟨i, schreierGraph_adj_iff.mpr ⟨hadj.ne, s, ?_, Or.inl h1⟩⟩
      rw [hS_sub_eq i]
      exact hi
    · have hns : -s ∈ S := hSymm s hs
      rw [← hPunion, Finset.mem_biUnion] at hns
      obtain ⟨i, _, hi⟩ := hns
      refine ⟨i, schreierGraph_adj_iff.mpr ⟨hadj.ne, -s, ?_, Or.inl h2⟩⟩
      rw [hS_sub_eq i]
      exact hi
  have hedge_uniq : ∀ {x y : addFreePart Bool (Fin n → ℤ)} {i j : Fin (m + 1)},
      (G_sub i).Adj x y → (G_sub j).Adj x y → i = j := by
    intro x y i j hi hj
    have hex_step : ∀ (r : Fin (m + 1)), (G_sub r).Adj x y →
        ∃ s ∈ S_part r, freeShift s x = y := fun r hr ↦ by
      rcases (schreierGraph_adj_iff.mp hr).2 with ⟨s, hs, h1 | h2⟩
      · rw [hS_sub_eq r] at hs
        exact ⟨s, hs, h1⟩
      · rw [hS_sub_eq r] at hs
        exact ⟨-s, hPsymm r s hs, h2⟩
    obtain ⟨s₁, hs₁, hxy₁⟩ := hex_step i hi
    obtain ⟨s₂, hs₂, hxy₂⟩ := hex_step j hj
    have hseq : s₁ = s₂ := freeShift_eq_iff_eq.mp (hxy₁.trans hxy₂.symm)
    by_contra hij
    exact Finset.disjoint_left.mp (hPdisj hij) hs₁ (hseq ▸ hs₂)
  let edgeIdx {x y : addFreePart Bool (Fin n → ℤ)} (h : G.Adj x y) : Fin (m + 1) :=
    (hedge_ex h).choose
  have edgeIdx_adj {x y : addFreePart Bool (Fin n → ℤ)} (h : G.Adj x y) :
      (G_sub (edgeIdx h)).Adj x y := (hedge_ex h).choose_spec
  have edgeIdx_eq_of {x y : addFreePart Bool (Fin n → ℤ)} (h : G.Adj x y)
      {i : Fin (m + 1)} (hi : (G_sub i).Adj x y) : edgeIdx h = i :=
    hedge_uniq (edgeIdx_adj h) hi
  have edgeIdx_symm {x y : addFreePart Bool (Fin n → ℤ)} (h : G.Adj x y) :
      edgeIdx h.symm = edgeIdx h :=
    edgeIdx_eq_of h.symm (edgeIdx_adj h).symm
  let Palette := Unit ⊕ Σ i : Fin (m + 1), Fin (nPart i) ⊕ Fin (nPart i)
  have hcardPalette : Fintype.card Palette = S.card + 1 := by
    have hsum : (∑ i : Fin (m + 1), 2 * nPart i) = S.card := by
      calc (∑ i : Fin (m + 1), 2 * nPart i)
          = ∑ i : Fin (m + 1), (S_part i).card :=
            Finset.sum_congr rfl fun i _ ↦ (hcard i).symm
        _ = (Finset.univ.biUnion S_part).card :=
            (Finset.card_biUnion fun i _ j _ hij ↦ hPdisj hij).symm
        _ = S.card := by rw [hPunion]
    simp only [Palette, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma,
      Fintype.card_fin]
    have h2 : (∑ i : Fin (m + 1), (nPart i + nPart i)) = S.card := by
      simpa only [two_mul] using hsum
    rw [h2, add_comm]
  let toFin : Palette ≃ Fin (S.card + 1) := Fintype.equivFinOfCardEq hcardPalette
  let embedColor : ∀ i : Fin (m + 1), RectColor (nPart i) → Fin (S.card + 1) :=
    fun i col ↦ toFin <|
      if hnc : IsNonCoreColor col then
        Sum.inr ⟨i, nonCoreColorEquiv (nPart i) ⟨col, hnc⟩⟩
      else
        Sum.inl ()
  have hembed_inj : ∀ i : Fin (m + 1), Function.Injective (embedColor i) := by
    intro i col₁ col₂ heq
    have heq' := toFin.injective heq
    by_cases h1 : IsNonCoreColor col₁ <;> by_cases h2 : IsNonCoreColor col₂
    · rw [dite_eq_left h1, dite_eq_left h2] at heq'
      have hsig :
          (⟨i, nonCoreColorEquiv (nPart i) ⟨col₁, h1⟩⟩ :
            Σ j : Fin (m + 1), Fin (nPart j) ⊕ Fin (nPart j)) =
          ⟨i, nonCoreColorEquiv (nPart i) ⟨col₂, h2⟩⟩ := Sum.inr.inj heq'
      have hsub := (nonCoreColorEquiv (nPart i)).injective
        (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)
      exact congrArg Subtype.val hsub
    · rw [dite_eq_left h1, dite_eq_right h2] at heq'
      simp only [reduceCtorEq] at heq'
    · rw [dite_eq_right h1, dite_eq_left h2] at heq'
      simp only [reduceCtorEq] at heq'
    · rw [isNonCoreColor_iff, not_not] at h1 h2
      exact h1.trans h2.symm
  have hembed_ne : ∀ {i₁ i₂ : Fin (m + 1)} (hne : i₁ ≠ i₂)
      {col₁ : RectColor (nPart i₁)} {col₂ : RectColor (nPart i₂)},
      embedColor i₁ col₁ = embedColor i₂ col₂ →
      col₁ = coreSpecialColor (nPart i₁) ∧ col₂ = coreSpecialColor (nPart i₂) := by
    intro i₁ i₂ hne col₁ col₂ heq
    have heq' := toFin.injective heq
    by_cases h1 : IsNonCoreColor col₁ <;> by_cases h2 : IsNonCoreColor col₂
    · rw [dite_eq_left h1, dite_eq_left h2] at heq'
      have hsig :
          (⟨i₁, nonCoreColorEquiv (nPart i₁) ⟨col₁, h1⟩⟩ :
            Σ j : Fin (m + 1), Fin (nPart j) ⊕ Fin (nPart j)) =
          ⟨i₂, nonCoreColorEquiv (nPart i₂) ⟨col₂, h2⟩⟩ := Sum.inr.inj heq'
      exact False.elim (hne (congrArg Sigma.fst hsig))
    · rw [dite_eq_left h1, dite_eq_right h2] at heq'
      simp only [reduceCtorEq] at heq'
    · rw [dite_eq_right h1, dite_eq_left h2] at heq'
      simp only [reduceCtorEq] at heq'
    · rw [isNonCoreColor_iff, not_not] at h1 h2
      exact ⟨h1, h2⟩
  let colEdge : Fin (m + 1) → Sym2 (addFreePart Bool (Fin n → ℤ)) → Fin (S.card + 1) :=
    fun i e ↦ if he : e ∈ (G_sub i).edgeSet then
      embedColor i (c_sub i ⟨e, he⟩)
    else toFin (Sum.inl ())
  let rawGlue : ∀ x y : addFreePart Bool (Fin n → ℤ), G.Adj x y → Fin (S.card + 1) :=
    fun x y h ↦ colEdge (edgeIdx h) s(x, y)
  have rawGlue_symm : ∀ x y (h : G.Adj x y), rawGlue y x h.symm = rawGlue x y h := fun x y h ↦ by
    dsimp only [rawGlue]
    rw [edgeIdx_symm h, Sym2.eq_swap]
  let c : G.EdgeLabeling (Fin (S.card + 1)) := EdgeLabeling.mk rawGlue rawGlue_symm
  have hc_get_of : ∀ {x y : addFreePart Bool (Fin n → ℤ)} (h : G.Adj x y)
      {i : Fin (m + 1)} (hi : (G_sub i).Adj x y),
      c.get x y h = embedColor i ((c_sub i).get x y hi) := by
    intro x y h i hi
    have hieq : edgeIdx h = i := edgeIdx_eq_of h hi
    have hmem : s(x, y) ∈ (G_sub i).edgeSet := hi
    change rawGlue x y h = _
    dsimp only [rawGlue, colEdge]
    rw [hieq, dite_eq_left hmem, EdgeLabeling.get_eq]
  have hc_proper : G.IsProperEdgeColoring c := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    have hi₁ : (G_sub (edgeIdx h₁)).Adj v w₁ := edgeIdx_adj h₁
    have hi₂ : (G_sub (edgeIdx h₂)).Adj v w₂ := edgeIdx_adj h₂
    simp only [← EdgeLabeling.get_eq] at hcol
    rw [hc_get_of h₁ hi₁, hc_get_of h₂ hi₂] at hcol
    by_cases hij : edgeIdx h₁ = edgeIdx h₂
    · generalize edgeIdx h₁ = i₁ at hi₁ hcol hij
      generalize edgeIdx h₂ = i₂ at hi₂ hcol hij
      subst hij
      exact (isProperEdgeColoring_iff_forall_adj.mp
        (hc_sub_spec i₁).1.isProperEdgeColoring) v w₁ w₂ hi₁ hi₂ (hembed_inj i₁ hcol)
    · obtain ⟨hc₁, hc₂⟩ := hembed_ne hij hcol
      have hv₁ := (hc_sub_spec (edgeIdx h₁)).2 v w₁ hi₁ hc₁
      have hv₂ := (hc_sub_spec (edgeIdx h₂)).2 v w₂ hi₂ hc₂
      have hemp := hK_disj (edgeIdx h₁) (edgeIdx h₂) hij
      rw [Set.eq_empty_iff_forall_notMem] at hemp
      exact False.elim (hemp v ⟨hv₁, hv₂⟩)
  have hc_cont : IsContinuousProperEdgeColoring G c := by
    rw [schreierGraph_isContinuousProperEdgeColoring_iff S hSymm h0]
    refine ⟨hc_proper, fun s hs ↦ ?_⟩
    have hs' : s ∈ S := hs
    rw [← hPunion, Finset.mem_biUnion] at hs'
    obtain ⟨i, _, hi_part⟩ := hs'
    have hs_sub : s ∈ S_sub i := by
      rw [hS_sub_eq i]
      exact hi_part
    have hgi : ∀ x : addFreePart Bool (Fin n → ℤ), (G_sub i).Adj x (freeShift s x) := fun x ↦
      schreierGraph_adj_iff.mpr
        ⟨fun h ↦ h0 (by simpa [eq_zero_of_freeShift_eq h.symm] using hs), s, hs_sub, Or.inl rfl⟩
    have hg : ∀ x : addFreePart Bool (Fin n → ℤ), G.Adj x (freeShift s x) := fun x ↦
      schreierGraph_adj_iff.mpr
        ⟨fun h ↦ h0 (by simpa [eq_zero_of_freeShift_eq h.symm] using hs), s, hs, Or.inl rfl⟩
    have hfun : (fun x : addFreePart Bool (Fin n → ℤ) ↦ c.get x (freeShift s x) (hg x)) =
        (fun col ↦ embedColor i col) ∘
          (fun p : {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) //
              (G_sub i).Adj p.1 p.2} ↦ (c_sub i) ⟨s(p.1.1, p.1.2), p.2⟩) ∘
          (fun x : addFreePart Bool (Fin n → ℤ) ↦ ⟨(x, freeShift s x), hgi x⟩) := by
      ext x
      dsimp only [Function.comp_apply]
      rw [hc_get_of (hg x) (hgi x), EdgeLabeling.get_eq]
    rw [hfun]
    have hcont₁ : Continuous (fun x : addFreePart Bool (Fin n → ℤ) ↦
        (⟨(x, freeShift s x), hgi x⟩ :
          {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) //
            (G_sub i).Adj p.1 p.2})) :=
      (continuous_id.prodMk (continuous_freeShift s)).subtype_mk hgi
    have hcont₂ := (hc_sub_spec i).1.continuous_prod
    exact continuous_of_discreteTopology.comp (hcont₂.comp hcont₁)
  exact ⟨c, hc_cont⟩

/-- Existence of a continuous proper edge $(|S| + 1)$-coloring of `F(S, 2^{\mathbb{Z}^n})`
for every $n \ge 1$ and every finite symmetric $0$-free generating set $S \subseteq \mathbb{Z}^n$.
-/
theorem exists_continuousProperEdgeColoring_schreierGraph {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hGen : AddSubgroup.closure (S : Set (Fin n → ℤ)) = ⊤) :
    ∃ c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling (Fin (S.card + 1)),
      IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c := by
  obtain ⟨m, S_part, hPsymm, hPne, hPind, hPdisj, hPunion, hP0_card, hPstep⟩ :=
    exists_linIndepSymm_partition hn hSymm h0 hGen
  cases m with
  | zero =>
    have hS0 : S_part 0 = S := by
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext i; simp [Fin.eq_zero i]
      simpa [huniv] using hPunion
    have hLinS : AddSubgroup.IsLinIndepSymm (S : Set (Fin n → ℤ)) := hS0 ▸ hPind 0
    have hcardS : S.card = 2 * n := hS0 ▸ hP0_card
    exact exists_continuousProperEdgeColoring_case_zero S hSymm h0 hLinS hcardS
  | succ m' =>
    exact exists_continuousProperEdgeColoring_case_succ S hSymm h0 S_part
      hPsymm hPne hPind hPdisj hPunion hPstep

/-- Main theorem: for every $n \ge 1$ and every finite symmetric generating
set $S \subseteq \mathbb{Z}^n \setminus \{0\}$ of $\mathbb{Z}^n$, the Schreier graph
$G = F(S, 2^{\mathbb{Z}^n})$ satisfies $\chi'_c(G) = \chi'(G) + 1 = |S| + 1$. -/
theorem contEdgeChromaticNumber_schreierGraph_eq_card_add_one {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hGen : AddSubgroup.closure (S : Set (Fin n → ℤ)) = ⊤) :
    contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) =
        (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).lineGraph.chromaticNumber + 1 ∧
      contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) =
        (S.card + 1 : ℕ∞) := by
  obtain ⟨c, hc⟩ := exists_continuousProperEdgeColoring_schreierGraph hn S hSymm h0 hGen
  have hle :
      contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) ≤
        ((S.card + 1 : ℕ) : ℕ∞) :=
    contEdgeChromaticNumber_le_of_isContinuousProperEdgeColoring hc
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    rw [Finset.coe_empty, AddSubgroup.closure_empty] at hGen
    have he : stdBasisVec n ⟨0, hn⟩ ∈ (⊥ : AddSubgroup (Fin n → ℤ)) := by
      rw [hGen]; exact AddSubgroup.mem_top _
    exact stdBasisVec_ne_zero ⟨0, hn⟩ (AddSubgroup.mem_bot.mp he)
  have hge := card_add_one_le_contEdgeChromaticNumber_schreierGraph S hSymm h0 hSne
  have heq :
      contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) =
        (S.card + 1 : ℕ∞) := by
    simpa only [Nat.cast_add, Nat.cast_one] using le_antisymm hle hge
  refine ⟨?_, heq⟩
  rw [heq, chromaticNumber_lineGraph_schreierGraph_eq_card S hSymm h0]

end MainTheoremProof

section Witnesses

/-- Joint non-vacuity witness on $\mathbb{Z}^2$ with the non-standard symmetric generating set
$S = \{\pm (1, 0), \pm (0, 1), \pm (1, 1)\}$: all standing hypotheses hold jointly, with
$|S| = 6$, $\chi'(F(S, 2^{\mathbb{Z}^2})) = 6$, $\chi'_c(F(S, 2^{\mathbb{Z}^2})) = 7$, and an
explicit continuous proper $7$-edge-coloring exists. -/
theorem mainTheorem_nonstandard_two_dim_witness :
    ∃ S : Finset (Fin 2 → ℤ),
      1 ≤ (2 : ℕ) ∧ (∀ s ∈ S, -s ∈ S) ∧ (0 : Fin 2 → ℤ) ∉ S ∧
      AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤ ∧ S.card = 6 ∧
      (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).lineGraph.chromaticNumber = 6 ∧
      contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))) = 7 ∧
      ∃ c : (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).EdgeLabeling (Fin 7),
        IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))) c := by
  let v₀ : Fin 2 → ℤ := ![1, 0]
  let v₁ : Fin 2 → ℤ := ![0, 1]
  let v₂ : Fin 2 → ℤ := ![1, 1]
  let S : Finset (Fin 2 → ℤ) := {v₀, -v₀, v₁, -v₁, v₂, -v₂}
  have hSymm : ∀ s ∈ S, -s ∈ S := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg v₀)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl (neg_neg v₁)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (neg_neg v₂)))))
  have h0 : (0 : Fin 2 → ℤ) ∉ S := by
    simp [S, funext_iff, Fin.forall_fin_two, v₀, v₁, v₂]
  have hGen : AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg : g = g 0 • v₀ + g 1 • v₁ := by
      ext i; fin_cases i <;> simp [v₀, v₁]
    rw [hg]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp [S])) _)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp [S])) _)
  have hcard : S.card = 6 := by
    have h1 : v₀ ∉ ({-v₀, v₁, -v₁, v₂, -v₂} : Finset (Fin 2 → ℤ)) := by
      simp [funext_iff, Fin.forall_fin_two, v₀, v₁, v₂]
    have h2 : (-v₀) ∉ ({v₁, -v₁, v₂, -v₂} : Finset (Fin 2 → ℤ)) := by
      simp [funext_iff, Fin.forall_fin_two, v₀, v₁, v₂]
    have h3 : v₁ ∉ ({-v₁, v₂, -v₂} : Finset (Fin 2 → ℤ)) := by
      simp [funext_iff, Fin.forall_fin_two, v₁, v₂]
    have h4 : (-v₁) ∉ ({v₂, -v₂} : Finset (Fin 2 → ℤ)) := by
      simp [funext_iff, Fin.forall_fin_two, v₁, v₂]
    have h5 : v₂ ∉ ({-v₂} : Finset (Fin 2 → ℤ)) := by
      simp [funext_iff, Fin.forall_fin_two, v₂]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
      Finset.card_insert_of_notMem h5, Finset.card_singleton]
  have hchi :
      (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).lineGraph.chromaticNumber = 6 := by
    rw [chromaticNumber_lineGraph_schreierGraph_eq_card S hSymm h0, hcard]; rfl
  have hchic :
      contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))) = 7 := by
    have h := (contEdgeChromaticNumber_schreierGraph_eq_card_add_one
      (by decide) S hSymm h0 hGen).2
    rw [h, hcard]
    norm_num
  obtain ⟨c₀, hc₀⟩ := exists_continuousProperEdgeColoring_schreierGraph (by decide) S hSymm h0 hGen
  let c7 : (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).EdgeLabeling (Fin 7) :=
    c₀.compRight (finCongr (by rw [hcard]))
  have hc7 :
      IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))) c7 :=
    hc₀.compRight_of_injective continuous_of_discreteTopology (Equiv.injective _)
  exact ⟨S, by decide, hSymm, h0, hGen, hcard, hchi, hchic, c7, hc7⟩

end Witnesses

end Papers.arxiv_2406_02825
