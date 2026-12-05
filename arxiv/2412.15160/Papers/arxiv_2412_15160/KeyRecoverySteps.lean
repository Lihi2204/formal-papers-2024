module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.Cryptanalysis
public import PaperLib.InformationTheory.Coding.SidelnikovShestakov

import Mathlib.LinearAlgebra.Lagrange

/-!
# Key-Recovery Steps 1–3 for Single-Twist TGRS Codes

Formalization of Step 1 Case 2 reconstruction from shortenings, Step 2 Sidelnikov–Shestakov
recovery (including outer hooks `h = 0` and `h = k - 1`), and Step 3 `(h, t, η)` recovery
from Section 5.2 of `arXiv:2412.15160v2` (`One_file.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### Section 5.2.1 Step 1 Case 2: Reconstruction from shortenings -/

section Step1Case2Reconstruction

private def evalOnFinset {F ι : Type*} [Field F] (α : ι → F) (S : Finset ι) :
    F[X] →ₗ[F] (S → F) where
  toFun f s := f.eval (α s.1)
  map_add' f g := by ext s; simp
  map_smul' c f := by ext s; simp

private theorem evalOnFinset_injOn {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) (S : Finset ι) :
    Set.InjOn (evalOnFinset α S) (Polynomial.degreeLT F S.card) := by
  intro f hf g hg hfg
  rw [← sub_eq_zero]
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero S hα.injOn ?_ fun i hi ↦ ?_
  · exact Polynomial.mem_degreeLT.mp (sub_mem hf hg)
  · have h := congrFun hfg ⟨i, hi⟩
    simp only [evalOnFinset, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [Polynomial.eval_sub, h, sub_self]

private theorem evalOnFinset_finrank {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) {S : Finset ι} {E : Submodule F F[X]}
    (hE : E ≤ Polynomial.degreeLT F S.card) :
    Module.finrank F (E.map (evalOnFinset α S)) = Module.finrank F E := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro x y hxy
  exact Subtype.ext (evalOnFinset_injOn hα S (hE x.2) (hE y.2) hxy)

/-- **Step 1 Case 2 reconstruction from shortenings (`One_file.tex:L1173-1178`)**: for any
`E ≤ Polynomial.degreeLT F k` of dimension `k - 1`, `3 ≤ k ≤ Fintype.card ι`, injective
`α : ι → F`, `v : ι → Fˣ`, and `a ≤ k - 2`, there exists a `(k - 1)`-member family of `a`-element
subsets `J : Fin (k - 1) → Finset ι` with empty total intersection `⋂ j, (J j : Set ι) = ∅` that
reconstructs `E` from its shortened ideals and `E.map (grsFullEvalLinearMap α v)` from the
corresponding zero-padded shortened codes. -/
theorem step1_case2_reconstruct_from_shortenings {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k a : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ Fintype.card ι) (ha : a ≤ k - 2)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) :
    ∃ J : Fin (k - 1) → Finset ι,
      (∀ j, (J j).card = a) ∧
      (⋂ j, (J j : Set ι)) = ∅ ∧
      (⨆ j, shortenedPolySubspace (vanishingPoly α (J j)) E) = E ∧
      (⨆ j, (E.map (grsFullEvalLinearMap α v)) ⊓
        (Submodule.pi (J j : Set ι) fun _ ↦ (⊥ : Submodule F F))) =
        E.map (grsFullEvalLinearMap α v) := by
  classical
  have hk_univ : k ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; exact hkn
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hk_univ
  have hES_le : E ≤ Polynomial.degreeLT F S.card := by rw [hScard]; exact hE
  let evS := evalOnFinset α S
  let ES : Submodule F (S → F) := E.map evS
  have hES_dim : Module.finrank F ES = k - 1 := by
    rw [evalOnFinset_finrank hα hES_le, hEdim]
  have hdual_sum := Submodule.finrank_add_finrank_euclideanDual ES
  rw [hES_dim, Fintype.card_coe, hScard] at hdual_sum
  have hdual_dim : Module.finrank F (Submodule.euclideanDual ES) = 1 := by omega
  have hdual_ne : Submodule.euclideanDual ES ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdual_dim; omega
  obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne
  have hw_span : Submodule.span F {w} = Submodule.euclideanDual ES := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)) ?_
    rw [finrank_span_singleton hw0, hdual_dim]
  have hES_dual : ES = Submodule.euclideanDual (Submodule.span F {w}) := by
    rw [hw_span, Submodule.euclideanDual_euclideanDual]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, w s₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hw0 (funext hnone)
  let S' : Finset S := Finset.univ.erase s₀
  have hS'card : S'.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, Fintype.card_coe, hScard]
  let e : Fin (k - 1) ≃ S' := (Finset.equivFinOfCardEq hS'card).symm
  let pt : Fin (k - 1) → S := fun r ↦ (e r).1
  have hpt_ne_s₀ : ∀ r, pt r ≠ s₀ := fun r ↦ (Finset.mem_erase.mp (e r).2).1
  have hpt_inj : Function.Injective pt := fun r₁ r₂ heq ↦
    e.injective (Subtype.ext heq)
  let u : Fin (k - 1) → S → F := fun r s ↦
    if s = s₀ then w (pt r) else if s = pt r then -w s₀ else 0
  have hu_mem : ∀ r, u r ∈ ES := by
    intro r
    rw [hES_dual, Submodule.mem_euclideanDual_span]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change (∑ s : S, w s * u r s) = 0
    have hsplit : (∑ s : S, w s * u r s) =
        w s₀ * u r s₀ + ∑ s ∈ Finset.univ.erase s₀, w s * u r s :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)).symm
    have hpt_mem : pt r ∈ Finset.univ.erase s₀ := (e r).2
    have hsplit2 : (∑ s ∈ Finset.univ.erase s₀, w s * u r s) =
        w (pt r) * u r (pt r) + ∑ s ∈ (Finset.univ.erase s₀).erase (pt r), w s * u r s :=
      (Finset.add_sum_erase _ _ hpt_mem).symm
    have hus₀ : u r s₀ = w (pt r) := by dsimp only [u]; simp
    have hupt : u r (pt r) = -w s₀ := by
      dsimp only [u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hpt_ne_s₀ r),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hrest : ∑ s ∈ (Finset.univ.erase s₀).erase (pt r), w s * u r s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hspt : s ≠ pt r := (Finset.mem_erase.mp hs).1
      have hss₀ : s ≠ s₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      have hus : u r s = 0 := by
        dsimp only [u]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hss₀,
          ite_eq_right_iff.mpr fun h ↦ absurd h hspt]
      rw [hus, mul_zero]
    rw [hsplit, hsplit2, hus₀, hupt, hrest]; ring
  let f : Fin (k - 1) → F[X] := fun r ↦ Classical.choose (Submodule.mem_map.mp (hu_mem r))
  have hf_mem : ∀ r, f r ∈ E := fun r ↦
    (Classical.choose_spec (Submodule.mem_map.mp (hu_mem r))).1
  have hf_ev : ∀ r, evS (f r) = u r := fun r ↦
    (Classical.choose_spec (Submodule.mem_map.mp (hu_mem r))).2
  have hex_J : ∀ r : Fin (k - 1),
      ∃ J₀ ⊆ (S.erase s₀.1).erase (pt r).1, J₀.card = a := by
    intro r
    refine Finset.exists_subset_card_eq ?_
    have h1 : (S.erase s₀.1).card = k - 1 := by rw [Finset.card_erase_of_mem s₀.2, hScard]
    have hpt_mem_er : (pt r).1 ∈ S.erase s₀.1 :=
      Finset.mem_erase.mpr ⟨Subtype.coe_injective.ne (hpt_ne_s₀ r), (pt r).2⟩
    rw [Finset.card_erase_of_mem hpt_mem_er, h1]; omega
  let J : Fin (k - 1) → Finset ι := fun r ↦ Classical.choose (hex_J r)
  have hJ_sub : ∀ r, J r ⊆ (S.erase s₀.1).erase (pt r).1 := fun r ↦
    (Classical.choose_spec (hex_J r)).1
  have hJ_card : ∀ r, (J r).card = a := fun r ↦ (Classical.choose_spec (hex_J r)).2
  have hJ_inter : (⋂ r, (J r : Set ι)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_iInter] at hx
    let r₀ : Fin (k - 1) := ⟨0, by omega⟩
    have hxr₀ := hJ_sub r₀ (hx r₀)
    have hxs₀ : x ≠ s₀.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hxr₀).2).1
    have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hxr₀).2).2
    let sx : S := ⟨x, hxS⟩
    have hsx_mem : sx ∈ S' := Finset.mem_erase.mpr ⟨fun h ↦ hxs₀ (congrArg Subtype.val h),
      Finset.mem_univ _⟩
    let rx : Fin (k - 1) := e.symm ⟨sx, hsx_mem⟩
    have hpt_rx : (pt rx).1 = x := by dsimp only [pt, rx]; rw [e.apply_symm_apply]
    have hxrx := hJ_sub rx (hx rx)
    rw [hpt_rx] at hxrx
    exact (Finset.mem_erase.mp hxrx).1 rfl
  have hf_li : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hev0 : ∑ s : Fin (k - 1), c s • u s = 0 := by
      simpa only [map_sum, map_smul, map_zero, hf_ev] using congrArg evS hc
    have hval := congrFun hev0 (pt r)
    rw [Finset.sum_apply] at hval
    have hsingle : (∑ s : Fin (k - 1), (c s • u s) (pt r)) = c r * (-w s₀) := by
      rw [Finset.sum_eq_single r]
      · simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [u]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hpt_ne_s₀ r),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro s _ hsr
        simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [u]
        have hne_pt : pt r ≠ pt s := fun h ↦ hsr (hpt_inj h).symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hpt_ne_s₀ r),
          ite_eq_right_iff.mpr fun h ↦ absurd h hne_pt, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hsingle, Pi.zero_apply, mul_eq_zero] at hval
    exact hval.resolve_right (neg_ne_zero.mpr hs₀)
  have hspan_E : Submodule.span F (Set.range f) = E := by
    have hle : Submodule.span F (Set.range f) ≤ E :=
      Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hf_mem r)
    have : FiniteDimensional F E :=
      Module.Finite.of_injective (Submodule.inclusion hE) (Submodule.inclusion_injective hE)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hf_li, Fintype.card_fin, hEdim]
  have hf_short : ∀ r, f r ∈ shortenedPolySubspace (vanishingPoly α (J r)) E := by
    intro r
    rw [mem_shortenedPolySubspace, vanishingPoly_dvd_iff_forall_eval_eq_zero hα (J r) (f r)]
    refine ⟨hf_mem r, fun i hi ↦ ?_⟩
    have hi_er := hJ_sub r hi
    have hip : i ≠ (pt r).1 := (Finset.mem_erase.mp hi_er).1
    have his₀ : i ≠ s₀.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi_er).2).1
    have hiS : i ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hi_er).2).2
    have hfev := congrFun (hf_ev r) ⟨i, hiS⟩
    simp only [evS, evalOnFinset, LinearMap.coe_mk, AddHom.coe_mk, u] at hfev
    have hne1 : (⟨i, hiS⟩ : S) ≠ s₀ := fun h ↦ his₀ (congrArg Subtype.val h)
    have hne2 : (⟨i, hiS⟩ : S) ≠ pt r := fun h ↦ hip (congrArg Subtype.val h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hfev
    exact hfev
  have hpoly_recon : (⨆ j, shortenedPolySubspace (vanishingPoly α (J j)) E) = E := by
    refine le_antisymm (iSup_le fun j ↦ ?_) ?_
    · rw [shortenedPolySubspace_def]; exact inf_le_left
    · nth_rw 1 [← hspan_E]
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact Submodule.mem_iSup_of_mem r (hf_short r)
  have hcode_recon :
      (⨆ j, (E.map (grsFullEvalLinearMap α v)) ⊓
        (Submodule.pi (J j : Set ι) fun _ ↦ (⊥ : Submodule F F))) =
      E.map (grsFullEvalLinearMap α v) := by
    have hmap : ∀ j,
        (E.map (grsFullEvalLinearMap α v)) ⊓
          (Submodule.pi (J j : Set ι) fun _ ↦ (⊥ : Submodule F F)) =
        (shortenedPolySubspace (vanishingPoly α (J j)) E).map (grsFullEvalLinearMap α v) :=
      fun j ↦ (map_shortenedPolySubspace_eq_inf_pi hα v (J j) E).symm
    simp_rw [hmap, ← Submodule.map_iSup, hpoly_recon]
  exact ⟨J, hJ_card, hJ_inter, hpoly_recon, hcode_recon⟩

end Step1Case2Reconstruction

/-! ### Section 5.2.2 Step 2: Recovery of evaluation points and multipliers -/

section Step2Recovery

/-- **Polynomial square characterization for `monomialOmit` (`One_file.tex:L1217-1225`)**: for
`2 ≤ k` and `h : Fin k`, `squareSubspace (monomialOmit F k {(h : ℕ)}) = degreeLT F (2 * k - 1)`
if and only if `2 ≤ (h : ℕ) ∧ (h : ℕ) + 3 ≤ k`. -/
theorem squareSubspace_monomialOmit_singleton_eq_iff (F : Type*) [Field F] {k : ℕ}
    (hk : 2 ≤ k) (h : Fin k) :
    Polynomial.squareSubspace (Polynomial.monomialOmit F k {(h : ℕ)}) =
      Polynomial.degreeLT F (2 * k - 1) ↔ 2 ≤ (h : ℕ) ∧ (h : ℕ) + 3 ≤ k :=
  Polynomial.squareSubspace_monomialOmit_singleton_eq_degreeLT_iff hk h.isLt

/-- **Step 2 code-level square characterization (`One_file.tex:L1214-1225`)**: for `2 ≤ k`,
`2 * k - 1 ≤ Fintype.card ι`, injective `α : ι → F`, `v : ι → Fˣ`, and `h : Fin k`,
`schurSquare ((monomialOmit F k {(h : ℕ)}).map (grsFullEvalLinearMap α v))` equals
`grsCode α (v * v) (2 * k - 1)` if and only if `2 ≤ (h : ℕ) ∧ (h : ℕ) + 3 ≤ k`. -/
theorem step2_square_monomial_subcode_eq {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ} (hk : 2 ≤ k)
    (hkn : 2 * k - 1 ≤ Fintype.card ι) (h : Fin k) :
    schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map (grsFullEvalLinearMap α v)) =
      grsCode α (v * v) (2 * k - 1) ↔ 2 ≤ (h : ℕ) ∧ (h : ℕ) + 3 ≤ k := by
  let ev := grsFullEvalLinearMap α (v * v)
  have hsq :
      schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map (grsFullEvalLinearMap α v)) =
        (Polynomial.squareSubspace (Polynomial.monomialOmit F k {(h : ℕ)})).map ev :=
    schurSquare_map_grsFullEvalLinearMap α v _
  have hgrs : grsCode α (v * v) (2 * k - 1) = (Polynomial.degreeLT F (2 * k - 1)).map ev :=
    grsCode_eq_map_degreeLT α (v * v) (2 * k - 1)
  rw [hsq, hgrs, ← squareSubspace_monomialOmit_singleton_eq_iff F hk h]
  constructor
  · intro heq
    have hsub₁ : Polynomial.squareSubspace (Polynomial.monomialOmit F k {(h : ℕ)}) ≤
        Polynomial.degreeLT F (Fintype.card ι) := by
      refine (Polynomial.squareSubspace_mono (Polynomial.monomialOmit_le_degreeLT k _)).trans ?_
      rw [Polynomial.squareSubspace_degreeLT (by omega)]
      exact Polynomial.degreeLT_mono hkn
    have hsub₂ : Polynomial.degreeLT F (2 * k - 1) ≤ Polynomial.degreeLT F (Fintype.card ι) :=
      Polynomial.degreeLT_mono hkn
    have hinj := injectiveOn_degreeLT_grsFullEvalLinearMap hα (v * v)
    refine le_antisymm ?_ ?_
    · intro p hp
      have hmem : ev p ∈ (Polynomial.degreeLT F (2 * k - 1)).map ev :=
        heq ▸ Submodule.mem_map_of_mem hp
      obtain ⟨q, hq, hqp⟩ := Submodule.mem_map.mp hmem
      exact (hinj (hsub₁ hp) (hsub₂ hq) hqp.symm) ▸ hq
    · intro q hq
      have hmem : ev q ∈
          (Polynomial.squareSubspace (Polynomial.monomialOmit F k {(h : ℕ)})).map ev :=
        heq.symm ▸ Submodule.mem_map_of_mem hq
      obtain ⟨p, hp, hpq⟩ := Submodule.mem_map.mp hmem
      exact (hinj (hsub₂ hq) (hsub₁ hp) hpq.symm) ▸ hp
  · intro heq; rw [heq]

/-- **Step 2 evaluation-point and multiplier recovery (`One_file.tex:L1214-1221`)**: when `2 ≤ k`,
`2 * k + 1 ≤ Fintype.card ι`, `2 ≤ (h : ℕ)`, `(h : ℕ) + 3 ≤ k`, and `α, α'` are injective,
an equality `schurSquare ((monomialOmit F k {(h : ℕ)}).map (grsFullEvalLinearMap α v)) =`
`grsCode α' w' (2 * k - 1)` implies `IsMobiusEquivalent α α'` and recovers `α'` and `w'` from
`(α, v)` via Sidelnikov–Shestakov (`CodingTheory.mobius_of_eq_grsCode`). -/
theorem step2_recover_eval_multiplier {F ι : Type*} [Field F] [Fintype ι]
    {α α' : ι → F} (hα : Function.Injective α) (hα' : Function.Injective α')
    (v w' : ι → Fˣ) {k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ Fintype.card ι)
    {h : Fin k} (hh1 : 2 ≤ (h : ℕ)) (hh2 : (h : ℕ) + 3 ≤ k)
    (heq : schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map
      (grsFullEvalLinearMap α v)) = grsCode α' w' (2 * k - 1)) :
    IsMobiusEquivalent α α' ∧
      ∃ (a b c d : F) (lam : Fˣ), a * d - b * c ≠ 0 ∧
        ∀ i : ι, c * α i + d ≠ 0 ∧ α' i = (a * α i + b) / (c * α i + d) ∧
          (w' i : F) = (lam : F) * (v i : F) ^ 2 * (c * α i + d) ^ (2 * k - 2) := by
  have hgrs : grsCode α' w' (2 * k - 1) = grsCode α (v * v) (2 * k - 1) := by
    rw [← heq, (step2_square_monomial_subcode_eq hα v hk (by omega) h).mpr ⟨hh1, hh2⟩]
  obtain ⟨a, b, c, d, lam, hdet, hall⟩ :=
    mobius_of_eq_grsCode hα hα' (m := 2 * k - 1) (by omega) (by omega) hgrs
  refine ⟨(isMobiusEquivalent_def α α').mpr
    ⟨a, b, c, d, hdet, fun i ↦ ⟨(hall i).1, (hall i).2.1⟩⟩,
    a, b, c, d, lam, hdet, fun i ↦ ⟨(hall i).1, (hall i).2.1, ?_⟩⟩
  have hwi := (hall i).2.2
  rw [show (2 * k - 1) - 1 = 2 * k - 2 by omega, Pi.mul_apply, Units.val_mul, ← sq] at hwi
  exact hwi

/-- **Step 2 pathological hook `h = k - 1` (`One_file.tex:L1217-1225`)**: for `2 ≤ k` and
`h = ⟨k - 1, _⟩`, `monomialOmit F k {(h : ℕ)} = degreeLT F (k - 1)`, so
`schurSquare ((monomialOmit F k {(h : ℕ)}).map (grsFullEvalLinearMap α v)) =`
`grsCode α (v * v) (2 * k - 3)`. -/
theorem step2_hook_pred_grs {F ι : Type*} [Field F] (α : ι → F) (v : ι → Fˣ)
    {k : ℕ} (hk : 2 ≤ k) (h : Fin k) (hh : (h : ℕ) = k - 1) :
    schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map (grsFullEvalLinearMap α v)) =
      grsCode α (v * v) (2 * k - 3) := by
  have hmono : Polynomial.monomialOmit F k {(h : ℕ)} = Polynomial.degreeLT F (k - 1) := by
    ext p
    rw [Polynomial.mem_monomialOmit, Polynomial.mem_degreeLT, Polynomial.mem_degreeLT]
    constructor
    · rintro ⟨hp, hp0⟩
      rcases eq_or_ne p 0 with rfl | hpne
      · exact WithBot.bot_lt_coe _
      · have hlt : p.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hpne).mpr hp
        have hne : p.natDegree ≠ k - 1 := by
          intro hdeg
          have hlc : p.leadingCoeff = 0 := by
            rw [← Polynomial.coeff_natDegree, hdeg, ← hh]
            exact hp0 (h : ℕ) (Set.mem_singleton _)
          exact Polynomial.leadingCoeff_ne_zero.mpr hpne hlc
        rw [Polynomial.degree_eq_natDegree hpne, Nat.cast_lt]
        omega
    · intro hp
      refine ⟨hp.trans (Nat.cast_lt.mpr (by omega)), fun j hj ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hj, hh]
      exact Polynomial.coeff_eq_zero_of_degree_lt hp
  rw [hmono, ← grsCode_eq_map_degreeLT, grsCode_schurSquare α v (by omega : 1 ≤ k - 1),
    show 2 * (k - 1) - 1 = 2 * k - 3 by omega]

/-- **Sidelnikov–Shestakov recovery for `h = k - 1`**: when `3 ≤ k` and
`2 * k - 1 ≤ Fintype.card ι`, the dimension `2 * k - 3` satisfies `2 ≤ 2 * k - 3` and
`(2 * k - 3) + 2 ≤ Fintype.card ι`, so Sidelnikov–Shestakov recovers `(α, v)` up to Möbius
equivalence from `schurSquare (M.map ev)`. -/
theorem step2_hook_pred_recover {F ι : Type*} [Field F] [Fintype ι]
    {α α' : ι → F} (hα : Function.Injective α) (hα' : Function.Injective α')
    (v w' : ι → Fˣ) {k : ℕ} (hk : 3 ≤ k) (hkn : 2 * k - 1 ≤ Fintype.card ι)
    (h : Fin k) (hh : (h : ℕ) = k - 1)
    (heq : schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map
      (grsFullEvalLinearMap α v)) = grsCode α' w' (2 * k - 3)) :
    IsMobiusEquivalent α α' ∧
      ∃ (a b c d : F) (lam : Fˣ), a * d - b * c ≠ 0 ∧
        ∀ i : ι, c * α i + d ≠ 0 ∧ α' i = (a * α i + b) / (c * α i + d) ∧
          (w' i : F) = (lam : F) * (v i : F) ^ 2 * (c * α i + d) ^ (2 * k - 4) := by
  have hgrs : grsCode α' w' (2 * k - 3) = grsCode α (v * v) (2 * k - 3) := by
    rw [← heq, step2_hook_pred_grs α v (by omega) h hh]
  obtain ⟨a, b, c, d, lam, hdet, hall⟩ :=
    mobius_of_eq_grsCode hα hα' (m := 2 * k - 3) (by omega) (by omega) hgrs
  refine ⟨(isMobiusEquivalent_def α α').mpr
    ⟨a, b, c, d, hdet, fun i ↦ ⟨(hall i).1, (hall i).2.1⟩⟩,
    a, b, c, d, lam, hdet, fun i ↦ ⟨(hall i).1, (hall i).2.1, ?_⟩⟩
  have hwi := (hall i).2.2
  rw [show (2 * k - 3) - 1 = 2 * k - 4 by omega, Pi.mul_apply, Units.val_mul, ← sq] at hwi
  exact hwi

/-- **Step 2 pathological hook `h = 0` (`One_file.tex:L1217-1225`)**: for `2 ≤ k`, `h = ⟨0, _⟩`,
and nonvanishing evaluation points `hα0 : ∀ i, α i ≠ 0`, factoring out `X` identifies
`(monomialOmit F k {(h : ℕ)}).map (grsFullEvalLinearMap α v)` with a `(k - 1)`-dimensional GRS
code, so its Schur square equals `grsCode α ((v * v) * (fun i ↦ Units.mk0 (α i) (hα0 i) ^ 2))`
`(2 * k - 3)`. -/
theorem step2_hook_zero_grs {F ι : Type*} [Field F] {α : ι → F} (hα0 : ∀ i, α i ≠ 0)
    (v : ι → Fˣ) {k : ℕ} (hk : 2 ≤ k) (h : Fin k) (hh : (h : ℕ) = 0) :
    schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map (grsFullEvalLinearMap α v)) =
      grsCode α ((v * v) * fun i ↦ Units.mk0 (α i) (hα0 i) ^ 2) (2 * k - 3) := by
  let αu : ι → Fˣ := fun i ↦ Units.mk0 (α i) (hα0 i)
  have hmap_eq :
      (Polynomial.monomialOmit F k {(h : ℕ)}).map (grsFullEvalLinearMap α v) =
        grsCode α (v * αu) (k - 1) := by
    ext y
    rw [Submodule.mem_map, mem_grsCode]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Polynomial.mem_monomialOmit] at hp
      have hp_root : p.IsRoot 0 := by
        rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, ← hh]
        exact hp.2 (h : ℕ) (Set.mem_singleton _)
      obtain ⟨g, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hp_root
      have hg_deg : g ∈ Polynomial.degreeLT F (k - 1) := by
        by_cases hg0 : g = 0
        · rw [hg0]; exact Submodule.zero_mem _
        · have hmul0 : (Polynomial.X - Polynomial.C (0 : F)) * g ≠ 0 :=
            mul_ne_zero (Polynomial.X_sub_C_ne_zero 0) hg0
          have hlt := (Polynomial.natDegree_lt_iff_degree_lt hmul0).mpr
            (Polynomial.mem_degreeLT.mp hp.1)
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 0) hg0,
            Polynomial.natDegree_X_sub_C] at hlt
          rw [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hg0]
          omega
      refine ⟨g, hg_deg, fun i ↦ ?_⟩
      simp only [grsFullEvalLinearMap_apply, Pi.mul_apply, Units.val_mul, αu, Units.val_mk0,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_zero]
      ring
    · rintro ⟨g, hg, hy⟩
      refine ⟨Polynomial.X * g, ?_, funext fun i ↦ ?_⟩
      · rw [Polynomial.mem_monomialOmit]
        refine ⟨?_, fun j hj ↦ ?_⟩
        · by_cases hg0 : g = 0
          · simp [hg0]
          · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr
              (Polynomial.mem_degreeLT.mp hg)
            rw [Polynomial.mem_degreeLT,
              ← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero Polynomial.X_ne_zero hg0),
              Polynomial.natDegree_X_mul hg0]
            omega
        · rw [Set.mem_singleton_iff.mp hj, hh, Polynomial.coeff_zero_eq_eval_zero]
          simp
      · rw [← hy i]
        simp only [grsFullEvalLinearMap_apply, Pi.mul_apply, Units.val_mul, αu, Units.val_mk0,
          Polynomial.eval_mul, Polynomial.eval_X]
        ring
  have hmult : (v * αu) * (v * αu) = (v * v) * fun i ↦ Units.mk0 (α i) (hα0 i) ^ 2 := by
    ext i; simp only [Pi.mul_apply, Units.val_mul, αu, sq]; ring
  rw [hmap_eq, grsCode_schurSquare α (v * αu) (by omega : 1 ≤ k - 1), hmult,
    show 2 * (k - 1) - 1 = 2 * k - 3 by omega]

/-- **Sidelnikov–Shestakov recovery for `h = 0`**: when `3 ≤ k`, `2 * k - 1 ≤ Fintype.card ι`,
and `∀ i, α i ≠ 0`, `schurSquare (M.map ev) = grsCode α' w' (2 * k - 3)` yields Möbius
equivalence `IsMobiusEquivalent α α'` and recovers `w'` via Sidelnikov–Shestakov. -/
theorem step2_hook_zero_recover {F ι : Type*} [Field F] [Fintype ι]
    {α α' : ι → F} (hα : Function.Injective α) (hα' : Function.Injective α')
    (hα0 : ∀ i, α i ≠ 0) (v w' : ι → Fˣ) {k : ℕ} (hk : 3 ≤ k)
    (hkn : 2 * k - 1 ≤ Fintype.card ι) (h : Fin k) (hh : (h : ℕ) = 0)
    (heq : schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map
      (grsFullEvalLinearMap α v)) = grsCode α' w' (2 * k - 3)) :
    IsMobiusEquivalent α α' ∧
      ∃ (a b c d : F) (lam : Fˣ), a * d - b * c ≠ 0 ∧
        ∀ i : ι, c * α i + d ≠ 0 ∧ α' i = (a * α i + b) / (c * α i + d) ∧
          (w' i : F) = (lam : F) * ((v i : F) * α i) ^ 2 * (c * α i + d) ^ (2 * k - 4) := by
  let αu : ι → Fˣ := fun i ↦ Units.mk0 (α i) (hα0 i)
  have hgrs : grsCode α' w' (2 * k - 3) = grsCode α ((v * v) * fun i ↦ αu i ^ 2) (2 * k - 3) := by
    rw [← heq, step2_hook_zero_grs hα0 v (by omega) h hh]
  obtain ⟨a, b, c, d, lam, hdet, hall⟩ :=
    mobius_of_eq_grsCode hα hα' (m := 2 * k - 3) (by omega) (by omega) hgrs
  refine ⟨(isMobiusEquivalent_def α α').mpr
    ⟨a, b, c, d, hdet, fun i ↦ ⟨(hall i).1, (hall i).2.1⟩⟩,
    a, b, c, d, lam, hdet, fun i ↦ ⟨(hall i).1, (hall i).2.1, ?_⟩⟩
  have hwi := (hall i).2.2
  rw [show (2 * k - 3) - 1 = 2 * k - 4 by omega] at hwi
  simp only [Pi.mul_apply, Units.val_mul, αu, Units.val_pow_eq_pow_val, Units.val_mk0] at hwi
  convert hwi using 2
  ring

end Step2Recovery

/-! ### Section 5.2.3 Step 3: Recovering `h`, `t`, and `η` -/

section Step3Recovery

private theorem finset_sum_coeff_kr {R ι : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X])
    (m : ℕ) : (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- **Step 3 hook recovery (`One_file.tex:L1236`)**: when `α` is injective, `k ≤ Fintype.card ι`,
`1 ≤ t`, `k + t ≤ Fintype.card ι`, `η ≠ 0`, and `h : Fin k`, for every `i : Fin k`,
`grsFullEvalLinearMap α v (Polynomial.X ^ (i : ℕ)) ∈ tgrsCode α v ![h] ![t] ![η]` if and only if
`i ≠ h`. -/
theorem step3_recover_hook {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k t : ℕ}
    (hk : k ≤ Fintype.card ι) (ht : 1 ≤ t) (htn : k + t ≤ Fintype.card ι)
    (h : Fin k) {η : F} (hη : η ≠ 0) :
    ∀ i : Fin k,
      grsFullEvalLinearMap α v (Polynomial.X ^ (i : ℕ)) ∈
        tgrsCode α v (![h] : Fin 1 → Fin k) ![t] ![η] ↔ i ≠ h := by
  intro i
  let ev := grsFullEvalLinearMap α v
  have hXi_grs : ev (Polynomial.X ^ (i : ℕ)) ∈ grsCode α v k := by
    rw [grsCode_eq_map_degreeLT]
    exact Submodule.mem_map_of_mem (by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr i.isLt)
  have hinf :
      tgrsCode α v (![h] : Fin 1 → Fin k) ![t] ![η] ⊓ grsCode α v k =
        (Polynomial.monomialOmit F k {(h : ℕ)}).map ev := by
    have h1 := tgrsCode_inf_grsCode hα v hk (h := (![h] : Fin 1 → Fin k)) (t := ![t])
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun r ↦ by fin_cases r; exact ht)
      (fun r ↦ by fin_cases r; simp; omega) (η := ![η]) (fun r ↦ by fin_cases r; exact hη)
    have hrange : (Fin.val '' Set.range (![h] : Fin 1 → Fin k)) = {(h : ℕ)} := by
      ext m; simp
    rwa [hrange] at h1
  have hiff_inf :
      ev (Polynomial.X ^ (i : ℕ)) ∈ tgrsCode α v (![h] : Fin 1 → Fin k) ![t] ![η] ↔
        ev (Polynomial.X ^ (i : ℕ)) ∈ (Polynomial.monomialOmit F k {(h : ℕ)}).map ev := by
    constructor
    · intro hc; exact hinf ▸ Submodule.mem_inf.mpr ⟨hc, hXi_grs⟩
    · intro hc; exact (Submodule.mem_inf.mp (hinf ▸ hc)).1
  rw [hiff_inf]
  have hinj := injectiveOn_degreeLT_grsFullEvalLinearMap hα v
  have hXi_deg : (Polynomial.X : F[X]) ^ (i : ℕ) ∈ Polynomial.degreeLT F (Fintype.card ι) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (lt_of_lt_of_le i.isLt hk)
  have hM_deg : Polynomial.monomialOmit F k {(h : ℕ)} ≤ Polynomial.degreeLT F (Fintype.card ι) :=
    (Polynomial.monomialOmit_le_degreeLT k _).trans (Polynomial.degreeLT_mono hk)
  constructor
  · intro hmem heq
    obtain ⟨p, hp, hpeq⟩ := Submodule.mem_map.mp hmem
    have hpeq' : p = Polynomial.X ^ (i : ℕ) := hinj (hM_deg hp) hXi_deg hpeq
    rw [hpeq', Polynomial.X_pow_mem_monomialOmit_iff, heq] at hp
    exact hp.2 rfl
  · intro hne
    refine Submodule.mem_map_of_mem ?_
    rw [Polynomial.X_pow_mem_monomialOmit_iff]
    exact ⟨i.isLt, fun heq ↦ hne (Fin.ext (Set.mem_singleton_iff.mp heq))⟩

/-- **Step 3 twist and coefficient recovery (`One_file.tex:L1238-1247`)**: when `α` is injective,
`k ≤ Fintype.card ι`, `1 ≤ t`, `k + t ≤ Fintype.card ι`, `η ≠ 0`, for any
`c ∈ tgrsCode α v ![h] ![t] ![η]` outside `(Polynomial.monomialOmit F k {(h : ℕ)}).map ev`, there
is a unique `f ∈ Polynomial.degreeLT F (Fintype.card ι)` with `ev f = c`, and it satisfies
`f ∈ tgrsPolySubspace ![h] ![t] ![η]`, `f ≠ 0`, `f.natDegree = k - 1 + t`, `f.coeff (h : ℕ) ≠ 0`,
and `η = f.coeff (k - 1 + t) / f.coeff (h : ℕ)`. -/
theorem step3_recover_twist_and_coeff {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k t : ℕ}
    (hk : k ≤ Fintype.card ι) (ht : 1 ≤ t) (htn : k + t ≤ Fintype.card ι)
    (h : Fin k) {η : F} (hη : η ≠ 0) {c : ι → F}
    (hc : c ∈ tgrsCode α v (![h] : Fin 1 → Fin k) ![t] ![η])
    (hc_not : c ∉ (Polynomial.monomialOmit F k {(h : ℕ)}).map
      (grsFullEvalLinearMap α v)) :
    (∃! f : F[X], f ∈ Polynomial.degreeLT F (Fintype.card ι) ∧
      grsFullEvalLinearMap α v f = c) ∧
    ∀ f : F[X], f ∈ Polynomial.degreeLT F (Fintype.card ι) →
      grsFullEvalLinearMap α v f = c →
      f ∈ tgrsPolySubspace (![h] : Fin 1 → Fin k) ![t] ![η] ∧
        f ≠ 0 ∧ f.natDegree = k - 1 + t ∧ f.coeff (h : ℕ) ≠ 0 ∧
        η = f.coeff (k - 1 + t) / f.coeff (h : ℕ) := by
  let ev := grsFullEvalLinearMap α v
  have hinj := injectiveOn_degreeLT_grsFullEvalLinearMap hα v
  have hP_deg : tgrsPolySubspace (![h] : Fin 1 → Fin k) ![t] ![η] ≤
      Polynomial.degreeLT F (Fintype.card ι) :=
    tgrsPolySubspace_le_degreeLT_card hk (fun r ↦ by fin_cases r; exact ht)
      (fun r ↦ by fin_cases r; simp; omega) ![η]
  obtain ⟨g, hgc⟩ := mem_tgrsCode.mp hc
  let f₀ : F[X] := tgrsTwistedPoly (![h] : Fin 1 → Fin k) ![t] ![η] g
  have hf₀_mem : f₀ ∈ tgrsPolySubspace (![h] : Fin 1 → Fin k) ![t] ![η] :=
    mem_tgrsPolySubspace.mpr ⟨g, rfl⟩
  have hf₀_deg : f₀ ∈ Polynomial.degreeLT F (Fintype.card ι) := hP_deg hf₀_mem
  have hex : ∃! f : F[X], f ∈ Polynomial.degreeLT F (Fintype.card ι) ∧ ev f = c :=
    ⟨f₀, ⟨hf₀_deg, hgc⟩, fun f ⟨hf_deg, hfc⟩ ↦ hinj hf_deg hf₀_deg (hfc.trans hgc.symm)⟩
  refine ⟨hex, fun f hf_deg hfc ↦ ?_⟩
  have hff₀ : f = f₀ := hinj hf_deg hf₀_deg (hfc.trans hgc.symm)
  subst hff₀
  have hf₀_not_M : f₀ ∉ Polynomial.monomialOmit F k {(h : ℕ)} := fun hm ↦
    hc_not (hgc ▸ Submodule.mem_map_of_mem hm)
  have hgh : g h ≠ 0 := by
    intro hg0
    apply hf₀_not_M
    rw [Polynomial.mem_monomialOmit]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT]
      dsimp only [f₀]
      rw [tgrsTwistedPoly_apply, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, hg0, mul_zero, map_zero, add_zero]
      refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j _ ↦ ?_
      exact (Polynomial.degree_monomial_le _ _).trans_lt (Nat.cast_lt.mpr j.isLt)
    · rw [Set.mem_singleton_iff.mp hj]
      dsimp only [f₀]
      rw [coeff_tgrsTwistedPoly_of_lt (fun r ↦ by fin_cases r; exact ht) ![η] g h]
      exact hg0
  have hcoeff_h : f₀.coeff (h : ℕ) = g h :=
    coeff_tgrsTwistedPoly_of_lt (fun r ↦ by fin_cases r; exact ht) ![η] g h
  have hcoeff_top : f₀.coeff (k - 1 + t) = η * g h := by
    dsimp only [f₀]
    rw [tgrsTwistedPoly_apply, Fin.sum_univ_one, Polynomial.coeff_add, finset_sum_coeff_kr]
    have hlow : (∑ j : Fin k, (Polynomial.monomial (j : ℕ) (g j)).coeff (k - 1 + t)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have := j.isLt
      have hne : (j : ℕ) ≠ k - 1 + t := by omega
      simp [Polynomial.coeff_monomial, hne]
    rw [hlow, zero_add]
    simp
  have hcoeff_top_ne : f₀.coeff (k - 1 + t) ≠ 0 := by
    rw [hcoeff_top]; exact mul_ne_zero hη hgh
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hgh (by rw [← hcoeff_h, h0, Polynomial.coeff_zero])
  have hf₀_lt : f₀ ∈ Polynomial.degreeLT F (k + t) :=
    tgrsPolySubspace_le_degreeLT (d := t) (fun r ↦ by fin_cases r; exact ht)
      (fun r ↦ by fin_cases r; exact le_rfl) ![η] hf₀_mem
  have hf₀_nat_lt : f₀.natDegree < k + t :=
    (Polynomial.natDegree_lt_iff_degree_lt hf₀_ne).mpr (Polynomial.mem_degreeLT.mp hf₀_lt)
  have hf₀_nat_ge : k - 1 + t ≤ f₀.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_top_ne
  have hk1 : 1 ≤ k := Nat.one_le_of_lt h.isLt
  have hf₀_nat : f₀.natDegree = k - 1 + t := by omega
  have hch_ne : f₀.coeff (h : ℕ) ≠ 0 := hcoeff_h ▸ hgh
  have hη_eq : η = f₀.coeff (k - 1 + t) / f₀.coeff (h : ℕ) := by
    rw [hcoeff_top, hcoeff_h, mul_div_cancel_right₀ _ hgh]
  exact ⟨hf₀_mem, hf₀_ne, hf₀_nat, hch_ne, hη_eq⟩

/-- **Unit multiplier scaling invariance of `tgrsCode`**: multiplying `v` by any nonzero scalar
`lam : Fˣ` leaves `tgrsCode α v h t η` invariant. -/
theorem tgrsCode_smul_multiplier {F ι κ : Type*} [Field F] [Fintype κ] {k : ℕ}
    (α : ι → F) (v : ι → Fˣ) (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) (lam : Fˣ) :
    tgrsCode α (fun i ↦ lam * v i) h t η = tgrsCode α v h t η := by
  ext y
  rw [mem_tgrsCode, mem_tgrsCode]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨lam.val • f, ?_⟩
    ext i
    simp only [grsFullEvalLinearMap_apply, eval_tgrsTwistedPoly, Units.val_mul,
      Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ j : Fin k, ((lam : F) * f j) * α i ^ (j : ℕ)) =
        (lam : F) * ∑ j : Fin k, f j * α i ^ (j : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ r : κ, η r * ((lam : F) * f (h r)) * α i ^ (k - 1 + t r)) =
        (lam : F) * ∑ r : κ, η r * f (h r) * α i ^ (k - 1 + t r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h1, h2]; ring
  · rintro ⟨f, rfl⟩
    refine ⟨lam⁻¹.val • f, ?_⟩
    ext i
    simp only [grsFullEvalLinearMap_apply, eval_tgrsTwistedPoly, Units.val_mul,
      Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ j : Fin k, ((↑lam⁻¹ : F) * f j) * α i ^ (j : ℕ)) =
        (↑lam⁻¹ : F) * ∑ j : Fin k, f j * α i ^ (j : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ r : κ, η r * ((↑lam⁻¹ : F) * f (h r)) * α i ^ (k - 1 + t r)) =
        (↑lam⁻¹ : F) * ∑ r : κ, η r * f (h r) * α i ^ (k - 1 + t r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hli : (lam : F) * (↑lam⁻¹ : F) = 1 := Units.mul_inv lam
    rw [h1, h2, ← mul_add, mul_comm (lam : F) (v i : F), mul_assoc (v i : F),
      ← mul_assoc (lam : F), hli, one_mul]

end Step3Recovery

end Papers.arxiv_2412_15160
