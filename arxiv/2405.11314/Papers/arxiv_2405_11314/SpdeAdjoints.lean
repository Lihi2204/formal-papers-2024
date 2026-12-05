module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2405_11314.SpdeMultiIndex

/-!
# SPDE Forest Grafting Product, Adjoint Differential Operators, and Formal Series Lifts

Formalization of Section 5.1 of Y. Bruned and Y. Hou, *Multi-indices coproducts from ODEs to
singular SPDEs* (`arXiv:2405.11314`), under standard Lean axioms: SPDE forest grafting `⋆_2` and
tensor pairing (`spdeDerivOfTrees`, `spdeForestDerivOp`, `spdeStarTwo`, `spdeTensorPair`),
spatial and multi-index adjoints (`spdePartialAdj`, `spdePartialAdjPow`, `spdeDerivAdj`,
`spdeDerivAdjOfTrees`, `spdeForestAdjOp`, `spdeWordOpAdj`), and `MvPowerSeries` series lifts and
2D SPDE adjoint evaluations (`spdeDerivAdjFamilySeries`, `coeff_spdeDerivAdjFamilySeries_exSpde1`).
-/

@[expose] public section

namespace Papers.arxiv_2405_11314.Spde

open MvPolynomial
open scoped TensorProduct

section InternalHelpers

private lemma noncommProd_eq_of_subset {M ι : Type*} [Monoid M] {u s : Finset ι} (f : ι → M)
    (hu : Set.Pairwise ↑u (Function.onFun Commute f))
    (hs : Set.Pairwise ↑s (Function.onFun Commute f)) (hsub : u ⊆ s)
    (hone : ∀ i ∈ s, i ∉ u → f i = 1) : u.noncommProd f hu = s.noncommProd f hs := by
  classical
  have hun : u ∪ (s \ u) = s := Finset.union_sdiff_of_subset hsub
  have hs' : Set.Pairwise ↑(u ∪ (s \ u)) (Function.onFun Commute f) := by rwa [hun]
  have h1 : (s \ u).noncommProd f (hs'.mono <| Finset.coe_subset.mpr Finset.subset_union_right) =
      1 := (Finset.noncommProd_eq_pow_card _ _ _ 1 fun i hi ↦
    hone i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2).trans (one_pow _)
  have hu' : u.noncommProd f hu =
      u.noncommProd f (hs'.mono <| Finset.coe_subset.mpr Finset.subset_union_left) :=
    Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _
  calc u.noncommProd f hu
      = u.noncommProd f (hs'.mono <| Finset.coe_subset.mpr Finset.subset_union_left) * 1 := by
          rw [hu', mul_one]
    _ = u.noncommProd f (hs'.mono <| Finset.coe_subset.mpr Finset.subset_union_left) *
          (s \ u).noncommProd f (hs'.mono <| Finset.coe_subset.mpr Finset.subset_union_right) := by
          rw [h1]
    _ = (u ∪ (s \ u)).noncommProd f hs' :=
          (Finset.noncommProd_union_of_disjoint disjoint_sdiff_self_right f hs').symm
    _ = s.noncommProd f hs := Finset.noncommProd_congr hun (fun _ _ ↦ rfl) hs'
private lemma noncommProd_finsupp_pow_single {M ι : Type*} [Monoid M] (T : ι → M)
    (hcomm : ∀ i j, Commute (T i) (T j)) (x : ι) (r : ℕ) :
    (Finsupp.single x r).support.noncommProd (fun i ↦ T i ^ Finsupp.single x r i)
      (fun i _ j _ _ ↦ Commute.pow_pow (hcomm i j) _ _) = T x ^ r := by
  rcases eq_or_ne r 0 with rfl | hr; · simp
  exact (Finset.noncommProd_congr (Finsupp.support_single x hr) (fun _ _ ↦ rfl) _).trans
    (by rw [Finset.noncommProd_singleton, Finsupp.single_eq_same])
private lemma noncommProd_finsupp_pow_add {M ι : Type*} [Monoid M] {T : ι → M}
    (hcomm : ∀ i j, Commute (T i) (T j)) (t₁ t₂ : ι →₀ ℕ) :
    (t₁ + t₂).support.noncommProd (fun i ↦ T i ^ (t₁ + t₂) i)
      (fun i _ j _ _ ↦ Commute.pow_pow (hcomm i j) _ _) =
    t₁.support.noncommProd (fun i ↦ T i ^ t₁ i) (fun i _ j _ _ ↦ Commute.pow_pow (hcomm i j) _ _) *
    t₂.support.noncommProd (fun i ↦ T i ^ t₂ i)
      (fun i _ j _ _ ↦ Commute.pow_pow (hcomm i j) _ _) := by
  classical
  let s := t₁.support ∪ t₂.support
  have hc (e : ι →₀ ℕ) (u : Finset ι) :
      Set.Pairwise ↑u (Function.onFun Commute fun i ↦ T i ^ e i) :=
    fun i _ j _ _ ↦ Commute.pow_pow (hcomm i j) _ _
  have hsub (e : ι →₀ ℕ) (he : e.support ⊆ s) := noncommProd_eq_of_subset _ (hc e _) (hc e s) he
    fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  change (t₁ + t₂).support.noncommProd _ (hc (t₁ + t₂) _) =
    t₁.support.noncommProd _ (hc t₁ _) * t₂.support.noncommProd _ (hc t₂ _)
  rw [hsub (t₁ + t₂) Finsupp.support_add, hsub t₁ Finset.subset_union_left,
    hsub t₂ Finset.subset_union_right, ← Finset.noncommProd_mul_distrib _ _ _ _
      (fun i _ j _ _ ↦ Commute.pow_pow (hcomm i j) _ _)]
  exact Finset.noncommProd_congr rfl (fun i _ ↦ by simp [pow_add]) _
private lemma prod_finRange_eq_noncommProd {M : Type*} [Monoid M] {n : ℕ} (T : Fin n → M)
    (k : Fin n → ℕ) (hcomm : ∀ i j, Commute (T i) (T j)) :
    ((List.finRange n).map fun i ↦ T i ^ k i).prod = Finset.univ.noncommProd (fun i ↦ T i ^ k i)
      (fun i _ j _ _ ↦ Commute.pow_pow (hcomm i j) _ _) :=
  (Finset.noncommProd_toFinset _ _ (fun i _ j _ _ ↦ Commute.pow_pow (hcomm i j) _ _)
    (List.nodup_finRange _)).symm.trans <| Finset.noncommProd_congr (by ext; simp) (fun _ _ ↦ rfl) _
private lemma mem_support_linearMap_apply {σ R : Type*} [CommSemiring R]
    (T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) {p : MvPolynomial σ R} {γ : σ →₀ ℕ}
    (hγ : γ ∈ (T p).support) : ∃ δ ∈ p.support, γ ∈ (T (monomial δ (p.coeff δ))).support := by
  classical
  have hp : T p = ∑ δ ∈ p.support, T (monomial δ (p.coeff δ)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hp] at hγ; exact Finset.mem_biUnion.mp (support_sum hγ)
private lemma support_pow_shift {σ R : Type*} [CommSemiring R]
    (T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (P : (σ →₀ ℕ) → ℤ) (Δ : ℤ)
    (hT : ∀ β γ a, γ ∈ (T (monomial β a)).support → P γ = P β + Δ) :
    ∀ (r : ℕ) (β γ : σ →₀ ℕ) (a : R),
      γ ∈ ((T ^ r) (monomial β a)).support → P γ = P β + (r : ℤ) * Δ
  | 0, _, γ, _, hγ => by
    rw [pow_zero, one_apply_eq_self] at hγ
    simp [Finset.mem_singleton.mp (support_monomial_subset hγ)]
  | r + 1, β, γ, a, hγ => by
    rw [pow_succ', mul_apply_eq_comp] at hγ; obtain ⟨δ, hδ, hγδ⟩ := mem_support_linearMap_apply T hγ
    rw [hT δ γ _ hγδ, support_pow_shift T P Δ hT r β δ a hδ]; push_cast; ring
private lemma support_noncommProd_pow_shift {σ R ι : Type*} [CommSemiring R]
    {T : ι → MvPolynomial σ R →ₗ[R] MvPolynomial σ R} {e : ι → ℕ} (P : (σ →₀ ℕ) → ℤ) (Δ : ℤ)
    (hT : ∀ i β γ a, γ ∈ (T i (monomial β a)).support → P γ = P β + Δ) {s : Finset ι}
    {hs : Set.Pairwise ↑s (Function.onFun Commute fun i ↦ T i ^ e i)} {β γ : σ →₀ ℕ} {a : R}
    (hγ : γ ∈ ((s.noncommProd (fun i ↦ T i ^ e i) hs) (monomial β a)).support) :
    P γ = P β + ((∑ i ∈ s, e i : ℕ) : ℤ) * Δ := by
  classical
  induction s using Finset.cons_induction_on generalizing β γ a with
  | empty =>
    rw [Finset.noncommProd_empty, one_apply_eq_self] at hγ
    simp [Finset.mem_singleton.mp (support_monomial_subset hγ)]
  | cons i s hi ih =>
    rw [Finset.noncommProd_cons, mul_apply_eq_comp] at hγ
    obtain ⟨δ, hδ, hγδ⟩ := mem_support_linearMap_apply (T i ^ e i) hγ
    rw [support_pow_shift (T i) P Δ (hT i) (e i) δ γ _ hγδ, ih hδ, Finset.sum_cons]; push_cast; ring
private lemma support_noncommProd_pow_eq {σ R ι : Type*} [CommSemiring R]
    {T : ι → MvPolynomial σ R →ₗ[R] MvPolynomial σ R} {e : ι → ℕ} (P : (σ →₀ ℕ) → ℕ)
    (hT : ∀ i β γ a, γ ∈ (T i (monomial β a)).support → P γ = P β) {s : Finset ι}
    {hs : Set.Pairwise ↑s (Function.onFun Commute fun i ↦ T i ^ e i)} {β γ : σ →₀ ℕ} {a : R}
    (hγ : γ ∈ ((s.noncommProd (fun i ↦ T i ^ e i) hs) (monomial β a)).support) : P γ = P β :=
  Int.ofNat.inj <| by
    simpa using support_noncommProd_pow_shift (fun δ ↦ (P δ : ℤ)) 0
      (fun i _ _ _ h ↦ by simp [hT i _ _ _ h]) hγ
private lemma eq_of_mem_support_shiftAdj {σ R : Type*} [CommSemiring R] {w b : R} {x y : σ}
    {β γ : σ →₀ ℕ} (hγ : γ ∈ (elementaryShiftAdjoint w x y (monomial β b)).support) :
    0 < β y ∧ γ = β - Finsupp.single y 1 + Finsupp.single x 1 := by
  classical
  rw [elementaryShiftAdjoint_monomial] at hγ; split_ifs at hγ with hpos
  · exact ⟨hpos, Finset.mem_singleton.mp (support_monomial_subset hγ)⟩
  · simp at hγ
private lemma spdeFertility_sub_single_add {L : Type*} {d : ℕ} {β : (L × CanonWord d) →₀ ℕ}
    {x y : L × CanonWord d} (hx : 0 < β x) {δ : ℤ}
    (hlen : (canonLength y.2 : ℤ) = (canonLength x.2 : ℤ) + δ) :
    spdeFertility (β - Finsupp.single x 1 + Finsupp.single y 1) = spdeFertility β - δ := by
  have hle : Finsupp.single x 1 ≤ β := Finsupp.single_le_iff.mpr hx
  have hsplit := congrArg spdeFertility (tsub_add_cancel_of_le hle).symm
  rw [spdeFertility_add, spdeFertility_single] at hsplit
  rw [spdeFertility_add, spdeFertility_single, hsplit, hlen]; push_cast; ring
private lemma spdeNorm_sub_single_add_eq {L : Type*} {d : ℕ} {β : (L × CanonWord d) →₀ ℕ}
    {x y : L × CanonWord d} (hx : 0 < β x) :
    spdeNorm (β - Finsupp.single x 1 + Finsupp.single y 1) = spdeNorm β := by
  have hle : Finsupp.single x 1 ≤ β := Finsupp.single_le_iff.mpr hx
  have hsplit := congrArg spdeNorm (tsub_add_cancel_of_le hle).symm
  rw [spdeNorm_add, spdeNorm_single] at hsplit; rw [spdeNorm_add, spdeNorm_single, hsplit]
private lemma bilin_pow_adj {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] R) (T T' : M →ₗ[R] M) (hadj : ∀ p q, B (T p) q = B p (T' q)) :
    ∀ (r : ℕ) (p q : M), B ((T ^ r) p) q = B p ((T' ^ r) q)
  | 0, _, _ => rfl
  | r + 1, p, q => by
    rw [pow_succ', mul_apply_eq_comp, hadj, bilin_pow_adj B T T' hadj r, pow_succ,
      mul_apply_eq_comp]
private lemma bilin_noncommProd_pow_adj {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (B : M →ₗ[R] M →ₗ[R] R) {T T' : ι → M →ₗ[R] M} {e : ι → ℕ}
    (hadj : ∀ i p q, B (T i p) q = B p (T' i q)) {s : Finset ι}
    {hs : Set.Pairwise ↑s (Function.onFun Commute fun i ↦ T i ^ e i)}
    {hs' : Set.Pairwise ↑s (Function.onFun Commute fun i ↦ T' i ^ e i)} (p q : M) :
    B ((s.noncommProd (fun i ↦ T i ^ e i) hs) p) q =
      B p ((s.noncommProd (fun i ↦ T' i ^ e i) hs') q) := by
  classical
  induction s using Finset.cons_induction_on generalizing p q with
  | empty => rw [Finset.noncommProd_empty, Finset.noncommProd_empty]; rfl
  | cons i s hi ih =>
    rw [Finset.noncommProd_cons, Finset.noncommProd_cons', mul_apply_eq_comp,
      bilin_pow_adj B (T i) (T' i) (hadj i) (e i), ih]; rfl
private lemma lsum_coeff_monomial {σ R : Type*} [CommSemiring R]
    (F : (σ →₀ ℕ) → MvPolynomial σ R) (β : σ →₀ ℕ) (b : R) :
    (Finsupp.lsum R (fun γ ↦ LinearMap.smulRight (LinearMap.id : R →ₗ[R] R) (F γ)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap) (monomial β b) = b • F β := by
  rw [LinearMap.comp_apply]; change (Finsupp.lsum R _) (Finsupp.single β b) = b • F β
  rw [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]
private lemma smul_shiftAdj_monomial {σ R : Type*} [CommSemiring R] (c : R) (x y : σ)
    (β : σ →₀ ℕ) (b : R) : b • elementaryShiftAdjoint c x y (monomial β 1) =
      elementaryShiftAdjoint c x y (monomial β b) := by
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
private lemma spdePair_elementaryShift_of_wordSym {L R : Type*} [CommSemiring R] {d : ℕ}
    {x y : L × CanonWord d} {kx ky c : ℕ} (hc : 0 < c) (hx : wordSym x.2 = kx * c)
    (hy : wordSym y.2 = ky * c) (α β : (L × CanonWord d) →₀ ℕ) (a b : R) :
    spdePair ((kx : R) • elementaryShift x y (monomial α a)) (monomial β b) =
      spdePair (monomial α a) (elementaryShiftAdjoint (ky : R) x y (monomial β b)) := by
  classical
  rw [elementaryShift_monomial, elementaryShiftAdjoint_monomial]
  by_cases hL : 0 < α x ∧ α - Finsupp.single x 1 + Finsupp.single y 1 = β
  · rcases hL with ⟨hαx, hβeq⟩
    have hle_x : Finsupp.single x 1 ≤ α := Finsupp.single_le_iff.mpr hαx
    have hβy : 0 < β y := by rw [← hβeq]; simp
    have hαeq : α = β - Finsupp.single y 1 + Finsupp.single x 1 := by
      rw [← hβeq, add_tsub_cancel_right, tsub_add_cancel_of_le hle_x]
    simp only [hαx, hβy, ↓reduceIte, smul_monomial, smul_eq_mul]
    rw [spdePair_monomial, spdePair_monomial]
    simp only [hβeq, ↓reduceIte]; simp only [← hαeq, ↓reduceIte]
    have hsym : spdeSym β * kx = spdeSym α * ky := by
      have hsf := congrArg spdeSym (show β + Finsupp.single x 1 = α + Finsupp.single y 1 by
        rw [← hβeq, add_right_comm, tsub_add_cancel_of_le hle_x])
      rw [spdeSym_add_single, spdeSym_add_single, hx, hy] at hsf
      exact Nat.eq_of_mul_eq_mul_right hc (by linarith)
    calc (spdeSym β : R) * ((kx : R) * ((α x : R) * a)) * b
        = ((spdeSym β * kx : ℕ) : R) * (α x : R) * a * b := by push_cast; ring
      _ = ((spdeSym α * ky : ℕ) : R) * (α x : R) * a * b := by rw [hsym]
      _ = (spdeSym α : R) * a * ((α x : R) * (ky : R) * b) := by push_cast; ring
  · have hR : ¬(0 < β y ∧ α = β - Finsupp.single y 1 + Finsupp.single x 1) := by
      rintro ⟨hβy, rfl⟩; exact hL ⟨by simp, by
        rw [add_tsub_cancel_right, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hβy)]⟩
    trans (0 : R)
    · split_ifs with hαx
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, spdePair_monomial, ite_eq_right,
          mul_zero]
        intro h; exact hL ⟨hαx, h⟩
      · simp
    · symm; split_ifs with hβy
      · rw [spdePair_monomial, ite_eq_right]; intro h; exact hR ⟨hβy, h⟩
      · simp
private noncomputable def mkShiftAdj {L R : Type*} [CommSemiring R] {d : ℕ}
    (Q : L × CanonWord d → Prop) [DecidablePred Q] (bwd : L × CanonWord d → L × CanonWord d)
    (wy : L × CanonWord d → ℕ) :
    MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R :=
  Finsupp.lsum R (fun β ↦ LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
    (∑ y ∈ β.support.filter Q, elementaryShiftAdjoint (wy y : R) (bwd y) y (monomial β 1))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
private lemma mkShiftAdj_monomial {L R : Type*} [CommSemiring R] {d : ℕ}
    (Q : L × CanonWord d → Prop) [DecidablePred Q] (bwd : L × CanonWord d → L × CanonWord d)
    (wy : L × CanonWord d → ℕ) (β : (L × CanonWord d) →₀ ℕ) (b : R) :
    mkShiftAdj Q bwd wy (monomial β b) =
      ∑ y ∈ β.support.filter Q, elementaryShiftAdjoint (wy y : R) (bwd y) y (monomial β b) := by
  rw [mkShiftAdj, lsum_coeff_monomial, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_shiftAdj_monomial _ _ _ _ _
private lemma spdePair_mkShiftAdj {L R : Type*} [CommSemiring R] {d : ℕ}
    (T : MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R)
    (P Q : L × CanonWord d → Prop) [DecidablePred P] [DecidablePred Q]
    (fwd bwd : L × CanonWord d → L × CanonWord d) (kx wy : L × CanonWord d → ℕ)
    (hT : ∀ α a, T (monomial α a) =
      ∑ x ∈ α.support.filter P, (kx x : R) • elementaryShift x (fwd x) (monomial α a))
    (hbf : ∀ x, P x → bwd (fwd x) = x) (hQfwd : ∀ x, P x → Q (fwd x))
    (hfb : ∀ y, Q y → P (bwd y) ∧ fwd (bwd y) = y)
    (hadj : ∀ x, P x → ∀ α β (a b : R),
      spdePair ((kx x : R) • elementaryShift x (fwd x) (monomial α a)) (monomial β b) =
        spdePair (monomial α a)
          (elementaryShiftAdjoint (wy (fwd x) : R) x (fwd x) (monomial β b)))
    (p q : MvPolynomial (L × CanonWord d) R) :
    spdePair (T p) q = spdePair p (mkShiftAdj Q bwd wy q) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial α a =>
    induction q using MvPolynomial.induction_on' with
    | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial β b =>
      rw [hT, mkShiftAdj_monomial]
      let s : Finset (L × CanonWord d) := α.support.filter P ∪ (β.support.filter Q).image bwd
      have hsP (x : L × CanonWord d) (hx : x ∈ s) : P x := by
        rcases Finset.mem_union.mp hx with h1 | h2; · exact (Finset.mem_filter.mp h1).2
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2; exact (hfb y (Finset.mem_filter.mp hy).2).1
      have hL : (∑ x ∈ α.support.filter P, (kx x : R) • elementaryShift x (fwd x) (monomial α a)) =
          ∑ x ∈ s, (kx x : R) • elementaryShift x (fwd x) (monomial α a) :=
        Finset.sum_subset Finset.subset_union_left fun x hx hxn ↦ by
          rw [elementaryShift_monomial]; simp [show ¬ 0 < α x from fun hp ↦
            hxn (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hp.ne', hsP x hx⟩)]
      let f (x : L × CanonWord d) :=
        elementaryShiftAdjoint (wy (fwd x) : R) x (fwd x) (monomial β b)
      have hR : (∑ y ∈ β.support.filter Q,
            elementaryShiftAdjoint (wy y : R) (bwd y) y (monomial β b)) = ∑ x ∈ s, f x := by
        have h1 : (∑ y ∈ β.support.filter Q,
              elementaryShiftAdjoint (wy y : R) (bwd y) y (monomial β b)) =
            ∑ y ∈ β.support.filter Q, f (bwd y) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          dsimp only [f]; rw [(hfb y (Finset.mem_filter.mp hy).2).2]
        have h2 : ∑ y ∈ β.support.filter Q, f (bwd y) =
            ∑ x ∈ (β.support.filter Q).image bwd, f x := by
          symm; refine Finset.sum_image fun y₁ hy₁ y₂ hy₂ e ↦ by
            rw [← (hfb y₁ (Finset.mem_filter.mp hy₁).2).2,
              ← (hfb y₂ (Finset.mem_filter.mp hy₂).2).2, e]
        have h3 : ∑ x ∈ (β.support.filter Q).image bwd, f x = ∑ x ∈ s, f x := by
          refine Finset.sum_subset Finset.subset_union_right fun x hx hxn ↦ ?_
          dsimp only [f]; rw [elementaryShiftAdjoint_monomial]
          simp [show ¬ 0 < β (fwd x) from fun hpos ↦ hxn <| Finset.mem_image.mpr ⟨fwd x,
            Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hpos.ne', hQfwd x (hsP x hx)⟩,
            hbf x (hsP x hx)⟩]
        exact h1.trans (h2.trans h3)
      rw [hL, hR, map_sum, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun x hx ↦ hadj x (hsP x hx) α β a b
private lemma eq_of_forall_spdePair_rat {L : Type*} {d : ℕ}
    {p₁ p₂ : MvPolynomial (L × CanonWord d) ℚ}
    (h : ∀ r : MvPolynomial (L × CanonWord d) ℚ, spdePair r p₁ = spdePair r p₂) : p₁ = p₂ := by
  ext α; have hα := h (monomial α 1); simp only [spdePair_monomial_left, mul_one] at hα
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (spdeSym_ne_zero α)) hα
private lemma map_mkShiftAdj {L R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂] {d : ℕ}
    (Q : L × CanonWord d → Prop) [DecidablePred Q] (bwd : L × CanonWord d → L × CanonWord d)
    (wy : L × CanonWord d → ℕ) (φ : R₁ →+* R₂) (p : MvPolynomial (L × CanonWord d) R₁) :
    mkShiftAdj (R := R₂) Q bwd wy (map φ p) = map φ (mkShiftAdj (R := R₁) Q bwd wy p) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial β b =>
    rw [map_monomial, mkShiftAdj_monomial, mkShiftAdj_monomial, map_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyβ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hy).1)
    rw [elementaryShiftAdjoint_monomial, elementaryShiftAdjoint_monomial]; simp [hyβ, map_monomial]
private lemma mkShiftAdj_comm_of_rat {L R : Type*} [CommSemiring R] {d : ℕ}
    (Q₁ Q₂ : L × CanonWord d → Prop) [DecidablePred Q₁] [DecidablePred Q₂]
    (bwd₁ bwd₂ : L × CanonWord d → L × CanonWord d) (wy₁ wy₂ : L × CanonWord d → ℕ)
    (hQ : ∀ β : (L × CanonWord d) →₀ ℕ,
      mkShiftAdj (R := ℚ) Q₁ bwd₁ wy₁ (mkShiftAdj (R := ℚ) Q₂ bwd₂ wy₂ (monomial β 1)) =
        mkShiftAdj (R := ℚ) Q₂ bwd₂ wy₂ (mkShiftAdj (R := ℚ) Q₁ bwd₁ wy₁ (monomial β 1)))
    (p : MvPolynomial (L × CanonWord d) R) :
    mkShiftAdj (R := R) Q₁ bwd₁ wy₁ (mkShiftAdj (R := R) Q₂ bwd₂ wy₂ p) =
      mkShiftAdj (R := R) Q₂ bwd₂ wy₂ (mkShiftAdj (R := R) Q₁ bwd₁ wy₁ p) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial β b =>
    have hN : mkShiftAdj (R := ℕ) Q₁ bwd₁ wy₁ (mkShiftAdj (R := ℕ) Q₂ bwd₂ wy₂ (monomial β 1)) =
        mkShiftAdj (R := ℕ) Q₂ bwd₂ wy₂ (mkShiftAdj (R := ℕ) Q₁ bwd₁ wy₁ (monomial β 1)) :=
      map_injective (Nat.castRingHom ℚ) Nat.cast_injective <| by
        simpa only [← map_mkShiftAdj, map_monomial, map_one] using hQ β
    have hbm : b • map (Nat.castRingHom R) (monomial β (1 : ℕ)) = monomial β b := by
      rw [map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
    simpa only [← map_mkShiftAdj, ← map_smul, hbm] using
      congrArg (fun q ↦ b • map (Nat.castRingHom R) q) hN

end InternalHelpers

/-! ### 1. SPDE Forest Grafting `⋆_2` and Tensor Pairing -/

section ForestGraftingAndTensorPair

/-- Composite derivation product `\prod_j (D^{(\mathbf{n}_j)})^{r_j}` of an SPDE tree vector. -/
noncomputable def spdeDerivOfTrees (L R : Type*) [CommSemiring R] {d : ℕ}
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R :=
  t.support.noncommProd (fun p ↦ (spdeDeriv L R p.2).toLinearMap ^ t p)
    fun p₁ _ p₂ _ _ ↦ Commute.pow_pow (commute_spdeDeriv p₁.2 p₂.2) _ _
theorem spdeDerivOfTrees_def (L R : Type*) [CommSemiring R] {d : ℕ}
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    spdeDerivOfTrees L R t = t.support.noncommProd (fun p ↦ (spdeDeriv L R p.2).toLinearMap ^ t p)
      fun p₁ _ p₂ _ _ ↦ Commute.pow_pow (commute_spdeDeriv p₁.2 p₂.2) _ _ := rfl
@[simp, grind =] theorem spdeDerivOfTrees_zero (L R : Type*) [CommSemiring R] {d : ℕ}
    (q : MvPolynomial (L × CanonWord d) R) : spdeDerivOfTrees L R 0 q = q := by
  rw [spdeDerivOfTrees_def]; simp
@[simp, grind =] theorem spdeDerivOfTrees_single (L R : Type*) [CommSemiring R] {d : ℕ}
    (p : SpdePopulated L d × (Fin (d + 1) → ℕ)) (r : ℕ) (q : MvPolynomial (L × CanonWord d) R) :
    spdeDerivOfTrees L R (Finsupp.single p r) q = (spdeDeriv L R p.2)^[r] q := by
  rw [spdeDerivOfTrees_def, noncommProd_finsupp_pow_single
    (fun x : SpdePopulated L d × (Fin (d + 1) → ℕ) ↦ (spdeDeriv L R x.2).toLinearMap)
    (fun x₁ x₂ ↦ commute_spdeDeriv x₁.2 x₂.2) p r, pow_apply_eq_iterate]; rfl
theorem spdeDerivOfTrees_add (L R : Type*) [CommSemiring R] {d : ℕ}
    (t₁ t₂ : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) (q : MvPolynomial (L × CanonWord d) R) :
    spdeDerivOfTrees L R (t₁ + t₂) q = spdeDerivOfTrees L R t₁ (spdeDerivOfTrees L R t₂ q) :=
  LinearMap.congr_fun
    (noncommProd_finsupp_pow_add (fun x₁ x₂ ↦ commute_spdeDeriv x₁.2 x₂.2) t₁ t₂) q
theorem spdeNorm_of_mem_support_spdeDerivOfTrees {L R : Type*} [CommSemiring R] {d : ℕ}
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeDerivOfTrees L R t (monomial β a)).support) : spdeNorm γ = spdeNorm β := by
  rw [spdeDerivOfTrees_def] at hγ
  exact support_noncommProd_pow_eq spdeNorm
    (fun p _ _ _ h ↦ spdeNorm_of_mem_support_spdeDeriv p.2 h) hγ
theorem spdeFertility_of_mem_support_spdeDerivOfTrees {L R : Type*} [CommSemiring R] {d : ℕ}
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeDerivOfTrees L R t (monomial β a)).support) :
    spdeFertility γ = spdeFertility β - (t.degree : ℤ) := by
  rw [spdeDerivOfTrees_def] at hγ
  have h := support_noncommProd_pow_shift spdeFertility (-1)
    (fun p _ _ _ h ↦ by
      simpa [sub_eq_add_neg] using spdeFertility_of_mem_support_spdeDeriv p.2 h) hγ
  rw [Finsupp.degree_apply]; linarith

/-- Differential operator `\partial^k \circ \prod_j (D^{(\mathbf{n}_j)})^{r_j}` of `f`. -/
noncomputable def spdeForestDerivOp (L R : Type*) [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) :
    MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R :=
  (spdePartialPow L R (spdeForestK f)).comp (spdeDerivOfTrees L R (spdeForestTrees f))
theorem spdeForestDerivOp_def (L R : Type*) [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) : spdeForestDerivOp L R f =
      (spdePartialPow L R (spdeForestK f)).comp (spdeDerivOfTrees L R (spdeForestTrees f)) := rfl
@[simp, grind =] theorem spdeForestDerivOp_zero (L R : Type*) [CommSemiring R] {d : ℕ}
    (q : MvPolynomial (L × CanonWord d) R) : spdeForestDerivOp L R 0 q = q := by
  rw [spdeForestDerivOp_def]; simp
theorem spdeForestDerivOp_one_eq_zero {L R : Type*} [CommSemiring R] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ} (hf : spdeForestTrees f ≠ 0) :
    spdeForestDerivOp L R f 1 = 0 := by
  classical
  set t := spdeForestTrees f
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hf
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hle : Finsupp.single p (t p) ≤ t := fun x ↦ by by_cases hx : x = p <;> simp [hx]
  have hiter0 (m : ℕ) : (spdeDeriv L R p.2)^[m] (0 : MvPolynomial (L × CanonWord d) R) = 0 :=
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, map_zero]) m
  rw [spdeForestDerivOp_def, LinearMap.comp_apply, show spdeForestTrees f = t from rfl,
    ← tsub_add_cancel_of_le hle, spdeDerivOfTrees_add, spdeDerivOfTrees_single, hr,
    Function.iterate_succ_apply, Derivation.map_one_eq_zero, hiter0, map_zero, map_zero]
theorem spdeNorm_of_mem_support_spdeForestDerivOp {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeForestDerivOp L R f (monomial β a)).support) : spdeNorm γ = spdeNorm β := by
  rw [spdeForestDerivOp_def, LinearMap.comp_apply] at hγ
  obtain ⟨δ, hδ, hγδ⟩ := mem_support_linearMap_apply (spdePartialPow L R (spdeForestK f)) hγ
  exact (spdeNorm_of_mem_support_spdePartialPow (spdeForestK f) hγδ).trans
    (spdeNorm_of_mem_support_spdeDerivOfTrees (spdeForestTrees f) hδ)
theorem spdeFertility_of_mem_support_spdeForestDerivOp {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeForestDerivOp L R f (monomial β a)).support) :
    spdeFertility γ = spdeFertility β - (spdeForestLength f : ℤ) := by
  rw [spdeForestDerivOp_def, LinearMap.comp_apply] at hγ
  obtain ⟨δ, hδ, hγδ⟩ := mem_support_linearMap_apply (spdePartialPow L R (spdeForestK f)) hγ
  rw [spdeFertility_of_mem_support_spdePartialPow (spdeForestK f) hγδ,
    spdeFertility_of_mem_support_spdeDerivOfTrees (spdeForestTrees f) hδ, spdeForestLength_def]

/-- Factorization of `spdeForestSym` into external symmetry times multi-index symmetry. -/
theorem spdeForestSym_eq_extSym_mul_symFactor {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestSym f = spdeForestExtSym f * spdeSym (spdeForestSum f) := spdeForestSym_def f

/-- SPDE forest grafting product `f \star_2 q = z^{\mathrm{spdeForestSum}(f)} \cdot D_f(q)`. -/
noncomputable def spdeStarTwo {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (q : MvPolynomial (L × CanonWord d) R) :
    MvPolynomial (L × CanonWord d) R := monomial (spdeForestSum f) 1 * spdeForestDerivOp L R f q
theorem spdeStarTwo_def {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (q : MvPolynomial (L × CanonWord d) R) :
    spdeStarTwo f q = monomial (spdeForestSum f) 1 * spdeForestDerivOp L R f q := rfl
@[simp, grind =] theorem spdeStarTwo_zero {L R : Type*} [CommSemiring R] {d : ℕ}
    (q : MvPolynomial (L × CanonWord d) R) : spdeStarTwo 0 q = q := by
  rw [spdeStarTwo_def, spdeForestSum_zero, spdeForestDerivOp_zero, monomial_zero', map_one, one_mul]
/-- Cut-shift factorization for pairing `spdeStarTwo f q` against a monic monomial `z^\beta`. -/
theorem spdePair_spdeStarTwo_monomial {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (q : MvPolynomial (L × CanonWord d) R)
    (β : (L × CanonWord d) →₀ ℕ) [Decidable (spdeForestSum f ≤ β)] :
    spdePair (spdeStarTwo f q) (monomial β 1) = if spdeForestSum f ≤ β then
      (spdeSym (spdeForestSum f) : R) *
        spdePair (spdeForestDerivOp L R f q) (monomial (β - spdeForestSum f) 1) else 0 := by
  rw [spdeStarTwo_def, spdePair_monomial_mul_monomial, one_mul]

/-- Symmetric bilinear pairing on `MvPolynomial (SpdeForestVar L d) R ⊗ MvPolynomial _ R`. -/
noncomputable def spdeTensorPair {L R : Type*} [CommSemiring R] {d : ℕ} :
    (MvPolynomial (SpdeForestVar L d) R ⊗[R] MvPolynomial (L × CanonWord d) R) →ₗ[R]
      (MvPolynomial (SpdeForestVar L d) R ⊗[R] MvPolynomial (L × CanonWord d) R) →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun P₁ q₁ ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun P₂ q₂ ↦ spdeForestPair P₁ P₂ * spdePair q₁ q₂)
      (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul, mul_assoc])
      (fun _ _ _ ↦ by simp [map_add, mul_add]) (fun _ _ _ ↦ by simp [map_smul, mul_left_comm]))
    (fun _ _ _ ↦ by apply TensorProduct.ext'; intro _ _; simp [map_add, add_mul])
    (fun _ _ _ ↦ by apply TensorProduct.ext'; intro _ _; simp [map_smul, mul_assoc])
    (fun _ _ _ ↦ by apply TensorProduct.ext'; intro _ _; simp [map_add, mul_add])
    (fun _ _ _ ↦ by apply TensorProduct.ext'; intro _ _; simp [map_smul, mul_left_comm])
@[simp, grind =] theorem spdeTensorPair_tmul {L R : Type*} [CommSemiring R] {d : ℕ}
    (P₁ P₂ : MvPolynomial (SpdeForestVar L d) R) (q₁ q₂ : MvPolynomial (L × CanonWord d) R) :
    spdeTensorPair (P₁ ⊗ₜ[R] q₁) (P₂ ⊗ₜ[R] q₂) = spdeForestPair P₁ P₂ * spdePair q₁ q₂ := by
  rw [spdeTensorPair, TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply]
theorem spdeTensorPair_comm {L R : Type*} [CommSemiring R] {d : ℕ}
    (x y : MvPolynomial (SpdeForestVar L d) R ⊗[R] MvPolynomial (L × CanonWord d) R) :
    spdeTensorPair x y = spdeTensorPair y x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ =>
    induction y using TensorProduct.inductionOn with
    | tmul _ _ => simp [spdeForestPair_comm, spdePair_comm]
    | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

end ForestGraftingAndTensorPair

/-! ### 2. Division-Free Spatial Adjoint `\bar{\partial}_i` and `\bar{\partial}^k` -/

section SpatialAdjoint

/-- Division-free polynomial adjoint `\bar{\partial}_i` of `\partial_i` over `CommSemiring R`. -/
noncomputable def spdePartialAdj (L R : Type*) [CommSemiring R] {d : ℕ} (i : Fin (d + 1)) :
    MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R :=
  Finsupp.lsum R (fun β : (L × CanonWord d) →₀ ℕ ↦ LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
    (∑ x ∈ β.support.filter (fun y ↦ 0 < y.2.1 i), elementaryShiftAdjoint (x.2.1 i : R)
      (x.1, (x.2.1 - Pi.single i 1, x.2.2)) x (monomial β 1))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
theorem spdePartialAdj_def (L R : Type*) [CommSemiring R] {d : ℕ} (i : Fin (d + 1)) :
    spdePartialAdj L R i = Finsupp.lsum R (fun β : (L × CanonWord d) →₀ ℕ ↦
      LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
        (∑ x ∈ β.support.filter (fun y ↦ 0 < y.2.1 i), elementaryShiftAdjoint (x.2.1 i : R)
          (x.1, (x.2.1 - Pi.single i 1, x.2.2)) x (monomial β 1))) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl
theorem spdePartialAdj_monomial (L R : Type*) [CommSemiring R] {d : ℕ} (i : Fin (d + 1))
    (β : (L × CanonWord d) →₀ ℕ) (b : R) : spdePartialAdj L R i (monomial β b) =
      ∑ x ∈ β.support.filter (fun y ↦ 0 < y.2.1 i), elementaryShiftAdjoint (x.2.1 i : R)
        (x.1, (x.2.1 - Pi.single i 1, x.2.2)) x (monomial β b) := mkShiftAdj_monomial _ _ _ β b
@[simp, grind =] theorem spdePartialAdj_C (L R : Type*) [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) (b : R) : spdePartialAdj L R i (C b) = 0 := by
  rw [← monomial_zero', spdePartialAdj_monomial]; simp
@[simp, grind =] theorem spdePartialAdj_one (L R : Type*) [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) : spdePartialAdj L R i 1 = 0 := by rw [← C_1, spdePartialAdj_C]

/-- Exact adjointness between `spdePartial L R i` and `spdePartialAdj L R i` under `spdePair`. -/
theorem spdePair_spdePartial_eq {L R : Type*} [CommSemiring R] {d : ℕ} (i : Fin (d + 1))
    (p q : MvPolynomial (L × CanonWord d) R) :
    spdePair (spdePartial L R i p) q = spdePair p (spdePartialAdj L R i q) :=
  spdePair_mkShiftAdj (spdePartial L R i).toLinearMap (fun _ ↦ True) (fun y ↦ 0 < y.2.1 i)
    (fun x ↦ (x.1, (x.2.1 + Pi.single i 1, x.2.2)))
    (fun y ↦ (y.1, (y.2.1 - Pi.single i 1, y.2.2))) (fun _ ↦ 1) (fun y ↦ y.2.1 i)
    (fun α a ↦ by simpa using spdePartial_monomial_eq_sum_elementaryShift L R i α a)
    (fun _ _ ↦ Prod.ext rfl (Prod.ext (by ext j; simp) rfl)) (fun _ _ ↦ by simp)
    (fun y hy ↦ ⟨trivial, Prod.ext rfl (Prod.ext (by
      ext j; by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [hj]) rfl)⟩)
    (fun x _ α β a b ↦ spdePair_elementaryShift_of_wordSym (wordSym_pos x.2)
      (one_mul (wordSym x.2)).symm (by simp) α β a b) p q

/-- Spatial adjoint operators `\bar{\partial}_i` and `\bar{\partial}_j` commute. -/
theorem spdePartialAdj_comm (L R : Type*) [CommSemiring R] {d : ℕ} (i j : Fin (d + 1))
    (p : MvPolynomial (L × CanonWord d) R) :
    spdePartialAdj L R i (spdePartialAdj L R j p) =
      spdePartialAdj L R j (spdePartialAdj L R i p) :=
  mkShiftAdj_comm_of_rat (fun y ↦ 0 < y.2.1 i) (fun y ↦ 0 < y.2.1 j)
    (fun y ↦ (y.1, (y.2.1 - Pi.single i 1, y.2.2)))
    (fun y ↦ (y.1, (y.2.1 - Pi.single j 1, y.2.2))) (fun y ↦ y.2.1 i) (fun y ↦ y.2.1 j)
    (fun β ↦ eq_of_forall_spdePair_rat (L := L) fun r ↦ by
      change spdePair r (spdePartialAdj L ℚ i (spdePartialAdj L ℚ j (monomial β 1))) =
        spdePair r (spdePartialAdj L ℚ j (spdePartialAdj L ℚ i (monomial β 1)))
      rw [← spdePair_spdePartial_eq, ← spdePair_spdePartial_eq, spdePartial_comm,
        spdePair_spdePartial_eq, spdePair_spdePartial_eq]) p
theorem commute_spdePartialAdj {L R : Type*} [CommSemiring R] {d : ℕ} (i j : Fin (d + 1)) :
    Commute (spdePartialAdj L R i) (spdePartialAdj L R j) :=
  LinearMap.ext fun p ↦ spdePartialAdj_comm L R i j p
theorem spdeNorm_of_mem_support_spdePartialAdj {L R : Type*} [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) {β γ : (L × CanonWord d) →₀ ℕ} {b : R}
    (hγ : γ ∈ (spdePartialAdj L R i (monomial β b)).support) : spdeNorm γ = spdeNorm β := by
  classical
  rw [spdePartialAdj_monomial] at hγ; obtain ⟨_, _, hγx⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨hx, rfl⟩ := eq_of_mem_support_shiftAdj hγx; exact spdeNorm_sub_single_add_eq hx
theorem spdeFertility_of_mem_support_spdePartialAdj {L R : Type*} [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) {β γ : (L × CanonWord d) →₀ ℕ} {b : R}
    (hγ : γ ∈ (spdePartialAdj L R i (monomial β b)).support) :
    spdeFertility γ = spdeFertility β := by
  classical
  rw [spdePartialAdj_monomial] at hγ; obtain ⟨x, _, hγx⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨hx, rfl⟩ := eq_of_mem_support_shiftAdj hγx
  simpa using spdeFertility_sub_single_add (x := x)
    (y := (x.1, (x.2.1 - Pi.single i 1, x.2.2))) (δ := 0) hx rfl

/-- Multi-index spatial adjoint `\bar{\partial}^k = \prod_{i=0}^d \bar{\partial}_i^{k_i}`. -/
noncomputable def spdePartialAdjPow (L R : Type*) [CommSemiring R] {d : ℕ} (k : Fin (d + 1) → ℕ) :
    MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R :=
  ((List.finRange (d + 1)).map fun i ↦ spdePartialAdj L R i ^ k i).prod
theorem spdePartialAdjPow_def (L R : Type*) [CommSemiring R] {d : ℕ} (k : Fin (d + 1) → ℕ) :
    spdePartialAdjPow L R k =
      ((List.finRange (d + 1)).map fun i ↦ spdePartialAdj L R i ^ k i).prod := rfl
private lemma spdePartialAdjPow_eq_noncommProd (L R : Type*) [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) : spdePartialAdjPow L R k =
      Finset.univ.noncommProd (fun i ↦ spdePartialAdj L R i ^ k i)
        (fun i _ j _ _ ↦ Commute.pow_pow (commute_spdePartialAdj i j) _ _) :=
  prod_finRange_eq_noncommProd _ k fun i j ↦ commute_spdePartialAdj i j
@[simp, grind =] theorem spdePartialAdjPow_zero (L R : Type*) [CommSemiring R] {d : ℕ}
    (p : MvPolynomial (L × CanonWord d) R) : spdePartialAdjPow L R 0 p = p := by
  have h1 : spdePartialAdjPow L R (0 : Fin (d + 1) → ℕ) = 1 := by rw [spdePartialAdjPow_def]; simp
  rw [h1, one_apply_eq_self]
@[simp, grind =] theorem spdePartialAdjPow_single (L R : Type*) [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) (n : ℕ) (p : MvPolynomial (L × CanonWord d) R) :
    spdePartialAdjPow L R (Pi.single i n) p = (spdePartialAdj L R i)^[n] p := by
  have hu : Set.Pairwise ↑({i} : Finset (Fin (d + 1)))
      (Function.onFun Commute fun j ↦ spdePartialAdj L R j ^ Pi.single i n j) := by simp
  have hs : Set.Pairwise ↑(Finset.univ : Finset (Fin (d + 1)))
      (Function.onFun Commute fun j ↦ spdePartialAdj L R j ^ Pi.single i n j) :=
    fun a _ b _ _ ↦ Commute.pow_pow (commute_spdePartialAdj a b) _ _
  have hprod : spdePartialAdjPow L R (Pi.single i n) = spdePartialAdj L R i ^ n := by
    rw [spdePartialAdjPow_eq_noncommProd]
    exact (noncommProd_eq_of_subset _ hu _ (Finset.subset_univ _) fun j _ hj ↦ by
      simp [Finset.mem_singleton.not.mp hj]).symm.trans
      (by rw [Finset.noncommProd_singleton, Pi.single_eq_same])
  rw [hprod, pow_apply_eq_iterate]
theorem spdePartialAdjPow_add (L R : Type*) [CommSemiring R] {d : ℕ} (k₁ k₂ : Fin (d + 1) → ℕ)
    (p : MvPolynomial (L × CanonWord d) R) : spdePartialAdjPow L R (k₁ + k₂) p =
      spdePartialAdjPow L R k₁ (spdePartialAdjPow L R k₂ p) := by
  have h : spdePartialAdjPow L R (k₁ + k₂) =
      spdePartialAdjPow L R k₁ * spdePartialAdjPow L R k₂ := by
    rw [spdePartialAdjPow_eq_noncommProd, spdePartialAdjPow_eq_noncommProd,
      spdePartialAdjPow_eq_noncommProd]
    refine (Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _).trans
      (Finset.noncommProd_mul_distrib _ _ _ _
        (fun i _ j _ _ ↦ Commute.pow_pow (commute_spdePartialAdj i j) _ _))
    simp [Pi.add_apply, pow_add]
  exact LinearMap.congr_fun h p
/-- Exact adjointness between `\partial^k` (`spdePartialPow`) and `\bar{\partial}^k`. -/
theorem spdePair_spdePartialPow_eq {L R : Type*} [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) (p q : MvPolynomial (L × CanonWord d) R) :
    spdePair (spdePartialPow L R k p) q = spdePair p (spdePartialAdjPow L R k q) := by
  rw [spdePartialPow_def, prod_finRange_eq_noncommProd _ k
      (fun i j ↦ LinearMap.ext fun r ↦ spdePartial_comm L R i j r),
    spdePartialAdjPow_eq_noncommProd]
  exact bilin_noncommProd_pow_adj spdePair (fun i r s ↦ spdePair_spdePartial_eq i r s) p q
/-- Differential-quotient formula for `\bar{\partial}_i` on a monic monomial over `CharZero 𝕜`. -/
theorem spdePartialAdj_monomial_eq_sum_pderiv (L 𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (i : Fin (d + 1)) (β : (L × CanonWord d) →₀ ℕ) :
    spdePartialAdj L 𝕜 i (monomial β 1) = ∑ x ∈ β.support.filter (fun y ↦ 0 < y.2.1 i),
      ((x.2.1 i : 𝕜) * (((β (x.1, (x.2.1 - Pi.single i 1, x.2.2)) + 1 : ℕ) : 𝕜) / (β x : 𝕜))) •
        (X (x.1, (x.2.1 - Pi.single i 1, x.2.2)) * pderiv x (monomial β 1)) := by
  classical
  rw [spdePartialAdj_monomial]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hxβ, hxpos⟩ := Finset.mem_filter.mp hx
  have hne : (x.1, (x.2.1 - Pi.single i 1, x.2.2)) ≠ x := fun heq ↦ by
    have hi := congrFun (congrArg Prod.fst (Prod.ext_iff.mp heq).2) i
    simp only [Pi.sub_apply, Pi.single_eq_same] at hi; omega
  rw [elementaryShiftAdjoint_monomial_eq_div_X_mul_pderiv (x.2.1 i : 𝕜)
    (x.1, (x.2.1 - Pi.single i 1, x.2.2)) x
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxβ)) 1]
  simp only [hne, ↓reduceIte]; congr 1; ring
theorem spdeNorm_of_mem_support_spdePartialAdjPow {L R : Type*} [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {b : R}
    (hγ : γ ∈ (spdePartialAdjPow L R k (monomial β b)).support) : spdeNorm γ = spdeNorm β := by
  rw [spdePartialAdjPow_eq_noncommProd] at hγ
  exact support_noncommProd_pow_eq spdeNorm
    (fun i _ _ _ h ↦ spdeNorm_of_mem_support_spdePartialAdj i h) hγ
theorem spdeFertility_of_mem_support_spdePartialAdjPow {L R : Type*} [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {b : R}
    (hγ : γ ∈ (spdePartialAdjPow L R k (monomial β b)).support) :
    spdeFertility γ = spdeFertility β := by
  rw [spdePartialAdjPow_eq_noncommProd] at hγ
  simpa using support_noncommProd_pow_shift spdeFertility 0
    (fun i _ _ _ h ↦ by simpa using spdeFertility_of_mem_support_spdePartialAdj i h) hγ

end SpatialAdjoint

/-! ### 3. Multi-Index Adjoint `\bar{D}^{(\mathbf{n})}`, `\bar{D}^w`, and Forest Adjoints -/

section MultiIndexAdjoint

private lemma multiFactorial_mul_multiBinom_mul {d : ℕ} {u l : Fin (d + 1) → ℕ} (hlu : l ≤ u) :
    (multiFactorial l * multiBinom u l) * multiFactorial (u - l) = multiFactorial u := by
  rw [multiFactorial_def, multiBinom_def, multiFactorial_def, multiFactorial_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Pi.sub_apply, mul_comm (l i).factorial]
    exact Nat.choose_mul_factorial_mul_factorial (hlu i)
private noncomputable def spdeDerivPart (L R : Type*) [CommSemiring R] {d : ℕ}
    (m l : Fin (d + 1) → ℕ) :
    Derivation R (MvPolynomial (L × CanonWord d) R) (MvPolynomial (L × CanonWord d) R) :=
  mkDerivation R fun x ↦ if l ≤ x.2.1 then ((multiFactorial l * multiBinom x.2.1 l : ℕ) : R) •
    X (x.1, (x.2.1 - l, x.2.2 + Finsupp.single m 1)) else 0
private lemma spdeDerivPart_X (L R : Type*) [CommSemiring R] {d : ℕ} (m l : Fin (d + 1) → ℕ)
    (x : L × CanonWord d) : spdeDerivPart L R m l (X x) = if l ≤ x.2.1 then
      ((multiFactorial l * multiBinom x.2.1 l : ℕ) : R) •
        X (x.1, (x.2.1 - l, x.2.2 + Finsupp.single m 1)) else 0 := by
  rw [spdeDerivPart, mkDerivation_X]
private lemma spdeDerivPart_comm_rat (L : Type*) {d : ℕ}
    (m₁ l₁ m₂ l₂ : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) ℚ) :
    spdeDerivPart L ℚ m₁ l₁ (spdeDerivPart L ℚ m₂ l₂ p) =
      spdeDerivPart L ℚ m₂ l₂ (spdeDerivPart L ℚ m₁ l₁ p) := by
  have hc {u l : Fin (d + 1) → ℕ} (h : l ≤ u) : ((multiFactorial l * multiBinom u l : ℕ) : ℚ) =
      (multiFactorial u : ℚ) / (multiFactorial (u - l) : ℚ) :=
    eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero _))
      (by exact_mod_cast multiFactorial_mul_multiBinom_mul h)
  have hcomp (m' l' m'' l'' : Fin (d + 1) → ℕ) (l₀ : L) (u : Fin (d + 1) → ℕ)
      (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
      spdeDerivPart L ℚ m' l' (spdeDerivPart L ℚ m'' l'' (X (l₀, (u, v)))) =
        if l' + l'' ≤ u then ((multiFactorial u : ℚ) / (multiFactorial (u - (l' + l'')) : ℚ)) •
          X (l₀, (u - (l' + l''), v + Finsupp.single m'' 1 + Finsupp.single m' 1)) else 0 := by
    rw [spdeDerivPart_X]; by_cases h12 : l' + l'' ≤ u
    · have hl2 : l'' ≤ u := fun i ↦ le_trans (Nat.le_add_left _ _) (h12 i)
      have hl1s : l' ≤ u - l'' := fun i ↦ by
        have h : l' i + l'' i ≤ u i := h12 i; simp only [Pi.sub_apply]; omega
      have hsub : u - l'' - l' = u - (l' + l'') := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hl2).elim, (spdeDerivPart L ℚ m' l').map_smul,
        spdeDerivPart_X, ite_eq_left_iff.mpr fun h ↦ (h hl1s).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h12).elim, smul_smul, hc hl2, hc hl1s, hsub,
        div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero _))]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h12 h).elim]; split_ifs with hl2
      · rw [(spdeDerivPart L ℚ m' l').map_smul, spdeDerivPart_X]
        simp [show ¬ l' ≤ u - l'' from fun hl1s ↦ h12 fun i ↦ by
          have h1 : l'' i ≤ u i := hl2 i; have h2 : l' i ≤ u i - l'' i := hl1s i
          simp only [Pi.add_apply]; omega]
      · simp
  induction p using MvPolynomial.induction_on with
  | C _ => simp [derivation_C]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X _ x ih =>
    rcases x with ⟨l₀, u, v⟩
    have hX : spdeDerivPart L ℚ m₁ l₁ (spdeDerivPart L ℚ m₂ l₂ (X (l₀, (u, v)))) =
        spdeDerivPart L ℚ m₂ l₂ (spdeDerivPart L ℚ m₁ l₁ (X (l₀, (u, v)))) := by
      rw [hcomp, hcomp, add_comm l₂ l₁, add_right_comm v]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, ih, hX]; ring
private noncomputable abbrev spdeDerivPartAdj (L R : Type*) [CommSemiring R] {d : ℕ}
    (m l : Fin (d + 1) → ℕ) :
    MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R :=
  mkShiftAdj (fun y ↦ 0 < y.2.2 m)
    (fun y ↦ (y.1, (y.2.1 + l, y.2.2 - Finsupp.single m 1))) (fun y ↦ y.2.2 m)
private lemma spdePair_spdeDerivPart_eq {L R : Type*} [CommSemiring R] {d : ℕ}
    (m l : Fin (d + 1) → ℕ) (p q : MvPolynomial (L × CanonWord d) R) :
    spdePair (spdeDerivPart L R m l p) q = spdePair p (spdeDerivPartAdj L R m l q) :=
  spdePair_mkShiftAdj (spdeDerivPart L R m l).toLinearMap (fun x ↦ l ≤ x.2.1)
    (fun y ↦ 0 < y.2.2 m) (fun x ↦ (x.1, (x.2.1 - l, x.2.2 + Finsupp.single m 1)))
    (fun y ↦ (y.1, (y.2.1 + l, y.2.2 - Finsupp.single m 1)))
    (fun x ↦ multiFactorial l * multiBinom x.2.1 l) (fun y ↦ y.2.2 m)
    (fun α a ↦ by
      classical
      change spdeDerivPart L R m l (monomial α a) = _
      rw [spdeDerivPart, mkDerivation_monomial, Finsupp.sum, Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hlu : l ≤ x.2.1
      · have hxpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        simp only [hlu, ↓reduceIte, elementaryShift_monomial, hxpos, smul_eq_C_mul, smul_eq_mul,
          C_mul_monomial, X, monomial_mul_monomial, mul_one]; congr 1; ring
      · simp [hlu])
    (fun x hx ↦ Prod.ext rfl (Prod.ext (by
      ext i; have hxi : l i ≤ x.2.1 i := hx i; simp only [Pi.add_apply, Pi.sub_apply]; omega)
      (add_tsub_cancel_right x.2.2 _))) (fun _ _ ↦ by simp)
    (fun y hy ↦ ⟨fun _ ↦ Nat.le_add_left _ _, Prod.ext rfl (Prod.ext (by ext i; simp)
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hy)))⟩)
    (fun x hx α β a b ↦ spdePair_elementaryShift_of_wordSym
      (mul_pos (multiFactorial_pos (x.2.1 - l)) (degreeFactorialProd_pos x.2.2))
      (by rw [wordSym_def, ← mul_assoc, multiFactorial_mul_multiBinom_mul hx])
      (by simpa [wordSym_def] using wordSym_add_single_n (x.2.1 - l) x.2.2 m) α β a b) p q
private lemma spdeDerivPartAdj_comm (L R : Type*) [CommSemiring R] {d : ℕ}
    (m₁ l₁ m₂ l₂ : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) R) :
    spdeDerivPartAdj L R m₁ l₁ (spdeDerivPartAdj L R m₂ l₂ p) =
      spdeDerivPartAdj L R m₂ l₂ (spdeDerivPartAdj L R m₁ l₁ p) :=
  mkShiftAdj_comm_of_rat _ _ _ _ _ _ (fun β ↦ eq_of_forall_spdePair_rat (L := L) fun r ↦ by
    rw [← spdePair_spdeDerivPart_eq, ← spdePair_spdeDerivPart_eq, spdeDerivPart_comm_rat,
      spdePair_spdeDerivPart_eq, spdePair_spdeDerivPart_eq]) p

/-- Multi-index adjoint operator `\bar{D}^{(\mathbf{n})}` over a field `𝕜`. -/
noncomputable def spdeDerivAdj (L 𝕜 : Type*) [Field 𝕜] {d : ℕ} (n : Fin (d + 1) → ℕ) :
    MvPolynomial (L × CanonWord d) 𝕜 →ₗ[𝕜] MvPolynomial (L × CanonWord d) 𝕜 :=
  Finsupp.lsum 𝕜 (fun β : (L × CanonWord d) →₀ ℕ ↦ LinearMap.smulRight (LinearMap.id : 𝕜 →ₗ[𝕜] 𝕜)
    (∑ y ∈ β.support, ∑ m ∈ y.2.2.support.filter (· ≤ n),
      elementaryShiftAdjoint ((y.2.2 m : 𝕜) / (multiFactorial (n - m) : 𝕜))
        (y.1, (y.2.1 + (n - m), y.2.2 - Finsupp.single m 1)) y (monomial β 1))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv 𝕜).toLinearMap
theorem spdeDerivAdj_def (L 𝕜 : Type*) [Field 𝕜] {d : ℕ} (n : Fin (d + 1) → ℕ) :
    spdeDerivAdj L 𝕜 n = Finsupp.lsum 𝕜 (fun β : (L × CanonWord d) →₀ ℕ ↦
      LinearMap.smulRight (LinearMap.id : 𝕜 →ₗ[𝕜] 𝕜)
        (∑ y ∈ β.support, ∑ m ∈ y.2.2.support.filter (· ≤ n),
          elementaryShiftAdjoint ((y.2.2 m : 𝕜) / (multiFactorial (n - m) : 𝕜))
            (y.1, (y.2.1 + (n - m), y.2.2 - Finsupp.single m 1)) y (monomial β 1))) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv 𝕜).toLinearMap := rfl
theorem spdeDerivAdj_monomial (L 𝕜 : Type*) [Field 𝕜] {d : ℕ} (n : Fin (d + 1) → ℕ)
    (β : (L × CanonWord d) →₀ ℕ) (b : 𝕜) : spdeDerivAdj L 𝕜 n (monomial β b) =
      ∑ y ∈ β.support, ∑ m ∈ y.2.2.support.filter (· ≤ n),
        elementaryShiftAdjoint ((y.2.2 m : 𝕜) / (multiFactorial (n - m) : 𝕜))
          (y.1, (y.2.1 + (n - m), y.2.2 - Finsupp.single m 1)) y (monomial β b) := by
  rw [spdeDerivAdj_def, lsum_coeff_monomial, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.trans
    (Finset.sum_congr rfl fun _ _ ↦ smul_shiftAdj_monomial _ _ _ _ _)
@[simp, grind =] theorem spdeDerivAdj_C (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (b : 𝕜) : spdeDerivAdj L 𝕜 n (C b) = 0 := by
  rw [← monomial_zero', spdeDerivAdj_monomial]; simp
@[simp, grind =] theorem spdeDerivAdj_one (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) : spdeDerivAdj L 𝕜 n 1 = 0 := by rw [← C_1, spdeDerivAdj_C]
private lemma sub_sub_of_mem_shiftSet {d : ℕ} {n l : Fin (d + 1) → ℕ} (hl : l ∈ shiftSet n n) :
    n - (n - l) = l := by
  have hle : l ≤ n := (mem_shiftSet_iff.mp hl).1
  ext i; have hli : l i ≤ n i := hle i; simp only [Pi.sub_apply]; omega
private lemma sum_shiftSet_sub {M : Type*} [AddCommMonoid M] {d : ℕ} (n : Fin (d + 1) → ℕ)
    (F : (Fin (d + 1) → ℕ) → M) : (∑ m ∈ shiftSet n n, F m) = ∑ l ∈ shiftSet n n, F (n - l) :=
  Finset.sum_nbij (fun m ↦ n - m)
    (fun _ _ ↦ mem_shiftSet_iff.mpr ⟨fun _ ↦ Nat.sub_le _ _, fun _ ↦ Nat.sub_le _ _⟩)
    (fun m₁ hm₁ m₂ hm₂ heq ↦ by
      dsimp only at heq; rw [← sub_sub_of_mem_shiftSet (Finset.mem_coe.mp hm₁),
        ← sub_sub_of_mem_shiftSet (Finset.mem_coe.mp hm₂), heq])
    (fun l hl ↦ ⟨n - l, mem_shiftSet_iff.mpr ⟨fun _ ↦ Nat.sub_le _ _, fun _ ↦ Nat.sub_le _ _⟩,
      sub_sub_of_mem_shiftSet (Finset.mem_coe.mp hl)⟩)
    (fun _ hm ↦ by rw [sub_sub_of_mem_shiftSet hm])
private lemma spdeDerivAdj_eq_sum_spdeDerivPartAdj (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (q : MvPolynomial (L × CanonWord d) 𝕜) : spdeDerivAdj L 𝕜 n q =
      ∑ m ∈ shiftSet n n, (multiFactorial (n - m) : 𝕜)⁻¹ • spdeDerivPartAdj L 𝕜 m (n - m) q := by
  induction q using MvPolynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add, Finset.sum_add_distrib]
  | monomial β b =>
    rw [spdeDerivAdj_monomial]
    conv_rhs =>
      simp only [spdeDerivPartAdj, mkShiftAdj_monomial, Finset.smul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
    simp_rw [smul_ite, smul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hypos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
    have hset : y.2.2.support.filter (· ≤ n) = (shiftSet n n).filter (fun m ↦ 0 < y.2.2 m) := by
      ext m; simp only [Finset.mem_filter, Finsupp.mem_support_iff, mem_shiftSet_iff, and_self]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, Nat.pos_of_ne_zero h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.ne', h1⟩⟩
    rw [hset]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [elementaryShiftAdjoint_monomial, elementaryShiftAdjoint_monomial]
    simp only [hypos, ↓reduceIte, smul_monomial, smul_eq_mul, div_eq_mul_inv]; congr 1; ring
private lemma spdeDeriv_eq_sum_spdeDerivPart (L 𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) 𝕜) : spdeDeriv L 𝕜 n p =
      ∑ m ∈ shiftSet n n, (multiFactorial (n - m) : 𝕜)⁻¹ • spdeDerivPart L 𝕜 m (n - m) p := by
  have hX (x : L × CanonWord d) : spdeDeriv L 𝕜 n (X x) = ∑ m ∈ shiftSet n n,
      (multiFactorial (n - m) : 𝕜)⁻¹ • spdeDerivPart L 𝕜 m (n - m) (X x) := by
    rcases x with ⟨l₀, u, v⟩
    rw [spdeDeriv_X, sum_shiftSet_sub]
    have hsub : shiftSet u n = (shiftSet n n).filter (· ≤ u) := by
      ext l; simp only [Finset.mem_filter, mem_shiftSet_iff]; tauto
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [sub_sub_of_mem_shiftSet hl, spdeDerivPart_X]
    split_ifs with hlu
    · have hne : (multiFactorial l : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero l)
      rw [smul_smul, Nat.cast_mul, inv_mul_cancel_left₀ hne]
    · simp
  induction p using MvPolynomial.induction_on with
  | C _ => simp [derivation_C]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add, Finset.sum_add_distrib]
  | mul_X _ x ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hX x, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add, mul_smul_comm, mul_smul_comm]

/-- Exact adjointness between `spdeDeriv` and `spdeDerivAdj` under `spdePair`. -/
theorem spdePair_spdeDeriv_eq {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (p q : MvPolynomial (L × CanonWord d) 𝕜) :
    spdePair (spdeDeriv L 𝕜 n p) q = spdePair p (spdeDerivAdj L 𝕜 n q) := by
  rw [spdeDeriv_eq_sum_spdeDerivPart, spdeDerivAdj_eq_sum_spdeDerivPartAdj, map_sum,
    LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, LinearMap.smul_apply, map_smul, spdePair_spdeDerivPart_eq]

/-- Multi-index adjoints `\bar{D}^{(m)}` and `\bar{D}^{(n)}` commute over any field `𝕜`. -/
theorem spdeDerivAdj_comm (L 𝕜 : Type*) [Field 𝕜] {d : ℕ} (m n : Fin (d + 1) → ℕ)
    (p : MvPolynomial (L × CanonWord d) 𝕜) :
    spdeDerivAdj L 𝕜 m (spdeDerivAdj L 𝕜 n p) = spdeDerivAdj L 𝕜 n (spdeDerivAdj L 𝕜 m p) := by
  simp_rw [spdeDerivAdj_eq_sum_spdeDerivPartAdj, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [smul_comm, spdeDerivPartAdj_comm]
theorem commute_spdeDerivAdj {L 𝕜 : Type*} [Field 𝕜] {d : ℕ} (m n : Fin (d + 1) → ℕ) :
    Commute (spdeDerivAdj L 𝕜 m) (spdeDerivAdj L 𝕜 n) :=
  LinearMap.ext fun p ↦ spdeDerivAdj_comm L 𝕜 m n p

/-- Differential-quotient formula for `\bar{D}^{(\mathbf{n})}` on a monic monomial. -/
theorem spdeDerivAdj_monomial_eq_sum_pderiv (L 𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (β : (L × CanonWord d) →₀ ℕ) : spdeDerivAdj L 𝕜 n (monomial β 1) =
      ∑ l ∈ shiftSet n n, ∑ y ∈ β.support.filter (fun y ↦ 0 < y.2.2 (n - l)),
        let uv : CanonWord d := (y.2.1 + l, y.2.2 - Finsupp.single (n - l) 1)
        ((((uv.2 (n - l) + 1 : ℕ) : 𝕜) * ((β (y.1, uv) + 1 : ℕ) : 𝕜)) /
          ((multiFactorial l : 𝕜) * (β y : 𝕜))) • (X (y.1, uv) * pderiv y (monomial β 1)) := by
  classical
  rw [spdeDerivAdj_eq_sum_spdeDerivPartAdj, sum_shiftSet_sub]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [sub_sub_of_mem_shiftSet hl, mkShiftAdj_monomial, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hyβ, hym⟩ := Finset.mem_filter.mp hy
  let uv : CanonWord d := (y.2.1 + l, y.2.2 - Finsupp.single (n - l) 1)
  have hne : (y.1, uv) ≠ y := fun heq ↦ by
    have hm := congrFun (congrArg DFunLike.coe (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2) (n - l)
    simp only [uv, Finsupp.tsub_apply, Finsupp.single_eq_same] at hm; omega
  have huv_m : uv.2 (n - l) + 1 = y.2.2 (n - l) := by
    simp only [uv, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  change (multiFactorial l : 𝕜)⁻¹ • elementaryShiftAdjoint (y.2.2 (n - l) : 𝕜) (y.1, uv) y
    (monomial β 1) = _
  rw [elementaryShiftAdjoint_monomial_eq_div_X_mul_pderiv (y.2.2 (n - l) : 𝕜) (y.1, uv) y
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hyβ)) 1]
  simp only [hne, ↓reduceIte, ← huv_m, smul_smul]; congr 1; rw [inv_mul_eq_div, div_div]; ring
theorem spdeNorm_of_mem_support_spdeDerivAdj {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {b : 𝕜}
    (hγ : γ ∈ (spdeDerivAdj L 𝕜 n (monomial β b)).support) : spdeNorm γ = spdeNorm β := by
  classical
  rw [spdeDerivAdj_monomial] at hγ; obtain ⟨_, _, hγy⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨_, _, hγm⟩ := Finset.mem_biUnion.mp (support_sum hγy)
  obtain ⟨hy, rfl⟩ := eq_of_mem_support_shiftAdj hγm; exact spdeNorm_sub_single_add_eq hy
theorem spdeFertility_of_mem_support_spdeDerivAdj {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {b : 𝕜}
    (hγ : γ ∈ (spdeDerivAdj L 𝕜 n (monomial β b)).support) :
    spdeFertility γ = spdeFertility β + 1 := by
  classical
  rw [spdeDerivAdj_monomial] at hγ; obtain ⟨y, _, hγy⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨m, hm, hγm⟩ := Finset.mem_biUnion.mp (support_sum hγy)
  obtain ⟨hypos, rfl⟩ := eq_of_mem_support_shiftAdj hγm
  have hmle : Finsupp.single m 1 ≤ y.2.2 := Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).1))
  let y' : L × CanonWord d := (y.1, (y.2.1 + (n - m), y.2.2 - Finsupp.single m 1))
  have hdeg : canonLength y'.2 + 1 = canonLength y.2 := by
    change y'.2.2.degree + 1 = y.2.2.degree
    simpa [y'] using congrArg Finsupp.degree (tsub_add_cancel_of_le hmle)
  have h1 := spdeFertility_sub_single_add (x := y) (y := y') (δ := -1) hypos (by omega); linarith

/-- Composite adjoint product `\prod_j (\bar{D}^{(\mathbf{n}_j)})^{r_j}` of a tree vector `t`. -/
noncomputable def spdeDerivAdjOfTrees (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    MvPolynomial (L × CanonWord d) 𝕜 →ₗ[𝕜] MvPolynomial (L × CanonWord d) 𝕜 :=
  t.support.noncommProd (fun p ↦ spdeDerivAdj L 𝕜 p.2 ^ t p)
    fun p₁ _ p₂ _ _ ↦ Commute.pow_pow (commute_spdeDerivAdj p₁.2 p₂.2) _ _
theorem spdeDerivAdjOfTrees_def (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    spdeDerivAdjOfTrees L 𝕜 t = t.support.noncommProd (fun p ↦ spdeDerivAdj L 𝕜 p.2 ^ t p)
      fun p₁ _ p₂ _ _ ↦ Commute.pow_pow (commute_spdeDerivAdj p₁.2 p₂.2) _ _ := rfl
@[simp, grind =] theorem spdeDerivAdjOfTrees_zero (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (q : MvPolynomial (L × CanonWord d) 𝕜) : spdeDerivAdjOfTrees L 𝕜 0 q = q := by
  rw [spdeDerivAdjOfTrees_def]; simp
theorem spdePair_spdeDerivOfTrees_eq {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) (p q : MvPolynomial (L × CanonWord d) 𝕜) :
    spdePair (spdeDerivOfTrees L 𝕜 t p) q = spdePair p (spdeDerivAdjOfTrees L 𝕜 t q) := by
  rw [spdeDerivOfTrees_def, spdeDerivAdjOfTrees_def]
  exact @bilin_noncommProd_pow_adj 𝕜 (MvPolynomial (L × CanonWord d) 𝕜)
    (SpdePopulated L d × (Fin (d + 1) → ℕ)) _ _ _ spdePair
    (fun x ↦ (spdeDeriv L 𝕜 x.2).toLinearMap) (fun x ↦ spdeDerivAdj L 𝕜 x.2) t
    (fun x r s ↦ spdePair_spdeDeriv_eq x.2 r s) t.support _ _ p q

/-- Forest adjoint operator `\prod_j (\bar{D}^{(\mathbf{n}_j)})^{r_j} \circ \bar{\partial}^k`. -/
noncomputable def spdeForestAdjOp (L 𝕜 : Type*) [Field 𝕜] {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    MvPolynomial (L × CanonWord d) 𝕜 →ₗ[𝕜] MvPolynomial (L × CanonWord d) 𝕜 :=
  (spdeDerivAdjOfTrees L 𝕜 (spdeForestTrees f)).comp (spdePartialAdjPow L 𝕜 (spdeForestK f))
theorem spdeForestAdjOp_def (L 𝕜 : Type*) [Field 𝕜] {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestAdjOp L 𝕜 f = (spdeDerivAdjOfTrees L 𝕜 (spdeForestTrees f)).comp
      (spdePartialAdjPow L 𝕜 (spdeForestK f)) := rfl
@[simp, grind =] theorem spdeForestAdjOp_zero (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (q : MvPolynomial (L × CanonWord d) 𝕜) : spdeForestAdjOp L 𝕜 0 q = q := by
  rw [spdeForestAdjOp_def]; simp
/-- Exact adjointness between `spdeForestDerivOp` and `spdeForestAdjOp` under `spdePair`. -/
theorem spdePair_spdeForestDerivOp_eq {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (p q : MvPolynomial (L × CanonWord d) 𝕜) :
    spdePair (spdeForestDerivOp L 𝕜 f p) q = spdePair p (spdeForestAdjOp L 𝕜 f q) := by
  rw [spdeForestDerivOp_def, spdeForestAdjOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
    spdePair_spdePartialPow_eq, spdePair_spdeDerivOfTrees_eq]
theorem spdeNorm_of_mem_support_spdeForestAdjOp {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {b : 𝕜}
    (hγ : γ ∈ (spdeForestAdjOp L 𝕜 f (monomial β b)).support) : spdeNorm γ = spdeNorm β := by
  rw [spdeForestAdjOp_def, LinearMap.comp_apply] at hγ
  obtain ⟨δ, hδ, hγδ⟩ :=
    mem_support_linearMap_apply (spdeDerivAdjOfTrees L 𝕜 (spdeForestTrees f)) hγ
  rw [spdeDerivAdjOfTrees_def] at hγδ
  exact (support_noncommProd_pow_eq spdeNorm
    (fun p _ _ _ h ↦ spdeNorm_of_mem_support_spdeDerivAdj p.2 h) hγδ).trans
    (spdeNorm_of_mem_support_spdePartialAdjPow (spdeForestK f) hδ)
theorem spdeFertility_of_mem_support_spdeForestAdjOp {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {b : 𝕜}
    (hγ : γ ∈ (spdeForestAdjOp L 𝕜 f (monomial β b)).support) :
    spdeFertility γ = spdeFertility β + (spdeForestLength f : ℤ) := by
  rw [spdeForestAdjOp_def, LinearMap.comp_apply] at hγ
  obtain ⟨δ, hδ, hγδ⟩ :=
    mem_support_linearMap_apply (spdeDerivAdjOfTrees L 𝕜 (spdeForestTrees f)) hγ
  rw [spdeDerivAdjOfTrees_def] at hγδ
  have ht := support_noncommProd_pow_shift spdeFertility 1
    (fun p _ _ _ h ↦ spdeFertility_of_mem_support_spdeDerivAdj p.2 h) hγδ
  have hk := spdeFertility_of_mem_support_spdePartialAdjPow (spdeForestK f) hδ
  rw [spdeForestLength_def, Finsupp.degree_apply]; linarith

/-- Adjoint differential operator `\bar{D}^w` associated to a canonical word `w : CanonWord d`. -/
noncomputable def spdeWordOpAdj (L 𝕜 : Type*) [Field 𝕜] {d : ℕ} (w : CanonWord d) :
    MvPolynomial (L × CanonWord d) 𝕜 →ₗ[𝕜] MvPolynomial (L × CanonWord d) 𝕜 :=
  (w.2.support.noncommProd (fun m ↦ spdeDerivAdj L 𝕜 m ^ w.2 m)
    fun m₁ _ m₂ _ _ ↦ Commute.pow_pow (commute_spdeDerivAdj m₁ m₂) _ _).comp
    (spdePartialAdjPow L 𝕜 w.1)
theorem spdeWordOpAdj_def (L 𝕜 : Type*) [Field 𝕜] {d : ℕ} (w : CanonWord d) :
    spdeWordOpAdj L 𝕜 w = (w.2.support.noncommProd (fun m ↦ spdeDerivAdj L 𝕜 m ^ w.2 m)
      fun m₁ _ m₂ _ _ ↦ Commute.pow_pow (commute_spdeDerivAdj m₁ m₂) _ _).comp
      (spdePartialAdjPow L 𝕜 w.1) := rfl
@[simp, grind =] theorem spdeWordOpAdj_zero (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (q : MvPolynomial (L × CanonWord d) 𝕜) : spdeWordOpAdj L 𝕜 0 q = q := by
  rw [spdeWordOpAdj_def]; simp
@[simp, grind =] theorem spdeWordOpAdj_single_b (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (i : Fin (d + 1)) (q : MvPolynomial (L × CanonWord d) 𝕜) :
    spdeWordOpAdj L 𝕜 (Pi.single i 1, 0) q = spdePartialAdj L 𝕜 i q := by
  rw [spdeWordOpAdj_def]; simp
@[simp, grind =] theorem spdeWordOpAdj_single_n (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (m : Fin (d + 1) → ℕ) (q : MvPolynomial (L × CanonWord d) 𝕜) :
    spdeWordOpAdj L 𝕜 (0, Finsupp.single m 1) q = spdeDerivAdj L 𝕜 m q := by
  rw [spdeWordOpAdj_def, LinearMap.comp_apply, spdePartialAdjPow_zero,
    noncommProd_finsupp_pow_single (fun m' ↦ spdeDerivAdj L 𝕜 m')
      (fun m₁ m₂ ↦ commute_spdeDerivAdj m₁ m₂) m 1, pow_one]
/-- Exact adjointness between `D^w` (`spdeWordOp`) and `\bar{D}^w` (`spdeWordOpAdj`). -/
theorem spdePair_spdeWordOp_eq {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (w : CanonWord d) (p q : MvPolynomial (L × CanonWord d) 𝕜) :
    spdePair (spdeWordOp L 𝕜 w p) q = spdePair p (spdeWordOpAdj L 𝕜 w q) := by
  rw [spdeWordOp_def, spdeWordOpAdj_def, LinearMap.comp_apply, LinearMap.comp_apply,
    spdePair_spdePartialPow_eq]
  exact bilin_noncommProd_pow_adj spdePair (fun m r s ↦ spdePair_spdeDeriv_eq m r s) p _

end MultiIndexAdjoint

/-! ### 4. Formal Infinite Series Lift (`MvPowerSeries`) and 2D SPDE Adjoint Computations -/

section FormalSeriesAndExample

/-- Coordinatewise `b_i`-letter count `\sum_x \gamma(x) \cdot x.2.1(i)` of an SPDE multi-index. -/
def spdeCoordB {L : Type*} {d : ℕ} (i : Fin (d + 1)) (γ : (L × CanonWord d) →₀ ℕ) : ℕ :=
  γ.sum fun x r ↦ r * x.2.1 i
private lemma spdeCoordB_add {L : Type*} {d : ℕ} (i : Fin (d + 1)) (α β : (L × CanonWord d) →₀ ℕ) :
    spdeCoordB i (α + β) = spdeCoordB i α + spdeCoordB i β :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
private lemma spdeCoordB_single {L : Type*} {d : ℕ} (i : Fin (d + 1)) (x : L × CanonWord d)
    (r : ℕ) :
    spdeCoordB i (Finsupp.single x r) = r * x.2.1 i := Finsupp.sum_single_index (zero_mul _)

/-- Maximum `i`-th coordinate of any `\mathbf{n}`-letter appearing in the support of `p`. -/
def spdeMaxNCoord {L R : Type*} [CommSemiring R] {d : ℕ}
    (p : MvPolynomial (L × CanonWord d) R) (i : Fin (d + 1)) : ℕ :=
  p.support.sup fun β ↦ β.support.sup fun y ↦ y.2.2.support.sup fun m ↦ m i

/-- Finite bounding box of shifts `l` capable of contributing to coefficient `γ`. -/
def spdeDerivAdjFamilyBox {L R : Type*} [CommSemiring R] {d : ℕ}
    (p : MvPolynomial (L × CanonWord d) R) (γ : (L × CanonWord d) →₀ ℕ) :
    Finset (Fin (d + 1) → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (spdeCoordB i γ + spdeMaxNCoord p i + 1)
theorem mem_spdeDerivAdjFamilyBox_of_coeff_ne_zero {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    {n₀ l : Fin (d + 1) → ℕ} {p : MvPolynomial (L × CanonWord d) 𝕜} {γ : (L × CanonWord d) →₀ ℕ}
    (h : MvPowerSeries.coeff γ ((spdeDerivAdj L 𝕜 (n₀ + l) p).toMvPowerSeries) ≠ 0) :
    l ∈ spdeDerivAdjFamilyBox p γ := by
  classical
  obtain ⟨β, hβ, hγβ⟩ :=
    mem_support_linearMap_apply (spdeDerivAdj L 𝕜 (n₀ + l)) (mem_support_iff.mpr h)
  rw [spdeDerivAdj_monomial] at hγβ; obtain ⟨y, hy, hγy⟩ := Finset.mem_biUnion.mp (support_sum hγβ)
  obtain ⟨m, hm, hγm⟩ := Finset.mem_biUnion.mp (support_sum hγy)
  obtain ⟨hypos, hEq⟩ := eq_of_mem_support_shiftAdj hγm
  obtain ⟨hm_supp, hm_le⟩ := Finset.mem_filter.mp hm
  simp only [spdeDerivAdjFamilyBox, Fintype.mem_piFinset, Finset.mem_range]; intro i
  have hle : Finsupp.single y 1 ≤ β := Finsupp.single_le_iff.mpr hypos
  have hsplit := congrArg (spdeCoordB i) (tsub_add_cancel_of_le hle).symm
  rw [spdeCoordB_add, spdeCoordB_single, one_mul] at hsplit
  have hγ_coord : spdeCoordB i γ = spdeCoordB i β + (n₀ i + l i - m i) := by
    rw [hEq, spdeCoordB_add, spdeCoordB_single, one_mul]
    simp only [Pi.add_apply, Pi.sub_apply]; omega
  have hmi_le : m i ≤ spdeMaxNCoord p i := (Finset.le_sup (f := fun m' ↦ m' i) hm_supp).trans <|
    (Finset.le_sup (f := fun y' : L × CanonWord d ↦ y'.2.2.support.sup fun m' ↦ m' i) hy).trans
      (Finset.le_sup (f := fun β' : (L × CanonWord d) →₀ ℕ ↦
        β'.support.sup fun y' ↦ y'.2.2.support.sup fun m' ↦ m' i) hβ)
  have hmli : m i ≤ n₀ i + l i := hm_le i; omega

/-- Formal power series summing `(spdeDerivAdj L 𝕜 (n₀ + l) p).toMvPowerSeries` over all `l`. -/
noncomputable def spdeDerivAdjFamilySeries (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (n₀ : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) 𝕜) :
    MvPowerSeries (L × CanonWord d) 𝕜 :=
  fun γ ↦ ∑ l ∈ spdeDerivAdjFamilyBox p γ,
    MvPowerSeries.coeff γ ((spdeDerivAdj L 𝕜 (n₀ + l) p).toMvPowerSeries)
theorem spdeDerivAdjFamilySeries_def (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (n₀ : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) 𝕜) :
    spdeDerivAdjFamilySeries L 𝕜 n₀ p = fun γ ↦ ∑ l ∈ spdeDerivAdjFamilyBox p γ,
      MvPowerSeries.coeff γ ((spdeDerivAdj L 𝕜 (n₀ + l) p).toMvPowerSeries) := rfl
@[simp, grind =] theorem coeff_spdeDerivAdjFamilySeries (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (n₀ : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) 𝕜) (γ : (L × CanonWord d) →₀ ℕ) :
    MvPowerSeries.coeff γ (spdeDerivAdjFamilySeries L 𝕜 n₀ p) = ∑ l ∈ spdeDerivAdjFamilyBox p γ,
      MvPowerSeries.coeff γ ((spdeDerivAdj L 𝕜 (n₀ + l) p).toMvPowerSeries) := rfl
theorem coeff_spdeDerivAdjFamilySeries_eq_sum_of_subset {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (n₀ : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) 𝕜) (γ : (L × CanonWord d) →₀ ℕ)
    {s : Finset (Fin (d + 1) → ℕ)} (hs : spdeDerivAdjFamilyBox p γ ⊆ s) :
    MvPowerSeries.coeff γ (spdeDerivAdjFamilySeries L 𝕜 n₀ p) =
      ∑ l ∈ s, MvPowerSeries.coeff γ ((spdeDerivAdj L 𝕜 (n₀ + l) p).toMvPowerSeries) :=
  Finset.sum_subset hs fun _ _ hl ↦ not_not.mp (mt mem_spdeDerivAdjFamilyBox_of_coeff_ne_zero hl)
theorem finite_support_coeff_spdeDerivAdj (L 𝕜 : Type*) [Field 𝕜] {d : ℕ}
    (n₀ : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) 𝕜) (γ : (L × CanonWord d) →₀ ℕ) :
    {l : Fin (d + 1) → ℕ |
      MvPowerSeries.coeff γ ((spdeDerivAdj L 𝕜 (n₀ + l) p).toMvPowerSeries) ≠ 0}.Finite :=
  (spdeDerivAdjFamilyBox p γ).finite_toSet.subset fun _ hl ↦
    mem_spdeDerivAdjFamilyBox_of_coeff_ne_zero hl

private def exW1 : CanonWord 1 := (![1, 0], 0)
private noncomputable def exW2 : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
private noncomputable def exW3 : CanonWord 1 := (![0, 1], 2 • Finsupp.single ![0, 1] 1)
private noncomputable def exWMm : CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
private noncomputable abbrev tri (w₁ w₂ w₃ : CanonWord 1) : (Unit × CanonWord 1) →₀ ℕ :=
  Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w₃) 1
private noncomputable abbrev exBetaBar0 : (Unit × CanonWord 1) →₀ ℕ := tri exW1 exW2 exWMm
private lemma support_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 : α →₀ ℕ).support =
      {a, b, c} := by
  have hs1 : (Finsupp.single a (1 : ℕ) + Finsupp.single b 1).support = {a, b} := by
    rw [Finsupp.support_add_eq (by simp [hab]), Finsupp.support_single _ one_ne_zero,
      Finsupp.support_single _ one_ne_zero]; rfl
  rw [Finsupp.support_add_eq (by rw [hs1, Finsupp.support_single _ one_ne_zero]; simp [hac.symm,
    hbc.symm]), hs1, Finsupp.support_single _ one_ne_zero]; ext; simp
private lemma cw_ne_fst {u₁ u₂ : Fin 2 → ℕ} {v₁ v₂ : (Fin 2 → ℕ) →₀ ℕ} (i : Fin 2)
    (h : u₁ i ≠ u₂ i) : ((u₁, v₁) : CanonWord 1) ≠ (u₂, v₂) :=
  fun e ↦ h (congrFun (congrArg Prod.fst e) i)
private lemma cw_ne_deg {u₁ u₂ : Fin 2 → ℕ} {v₁ v₂ : (Fin 2 → ℕ) →₀ ℕ}
    (h : v₁.degree ≠ v₂.degree) : ((u₁, v₁) : CanonWord 1) ≠ (u₂, v₂) :=
  fun e ↦ h (congrArg (fun w : CanonWord 1 ↦ w.2.degree) e)
private lemma exW_ne :
    exW1 ≠ exW2 ∧ exW1 ≠ exW3 ∧ exW2 ≠ exW3 ∧ exW1 ≠ exWMm ∧ exW2 ≠ exWMm ∧ exW3 ≠ exWMm :=
  ⟨cw_ne_deg (by simp), cw_ne_deg (by simp [Finsupp.smul_single]),
    cw_ne_deg (by simp [Finsupp.smul_single]), cw_ne_deg (by simp [Finsupp.smul_single]),
    cw_ne_deg (by simp [Finsupp.smul_single]), cw_ne_fst 1 (by decide)⟩
private lemma sum_shiftAdj_nsmul_single {𝕜 : Type*} [Field 𝕜] (n m₀ : Fin 2 → ℕ) {r : ℕ}
    (hr : r ≠ 0) {β : (Unit × CanonWord 1) →₀ ℕ} (hβ : 0 < β ((), (0, r • Finsupp.single m₀ 1))) :
    (∑ m ∈ (r • Finsupp.single m₀ 1).support.filter (· ≤ n),
      elementaryShiftAdjoint
        (((r • Finsupp.single m₀ (1 : ℕ)) m : 𝕜) / (multiFactorial (n - m) : 𝕜))
        ((), ((0 : Fin 2 → ℕ) + (n - m), r • Finsupp.single m₀ 1 - Finsupp.single m 1))
        ((), (0, r • Finsupp.single m₀ 1)) (monomial β 1)) =
    if m₀ ≤ n then
      let w' : CanonWord 1 := (n - m₀, (r - 1) • Finsupp.single m₀ 1)
      let γ := β - Finsupp.single ((), (0, r • Finsupp.single m₀ 1)) 1 + Finsupp.single ((), w') 1
      monomial γ ((γ ((), w') : 𝕜) * ((r : 𝕜) / (multiFactorial (n - m₀) : 𝕜))) else 0 := by
  classical
  have hsupp : (r • Finsupp.single m₀ 1).support = {m₀} := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]; exact Finsupp.support_single _ hr
  rw [hsupp, Finset.filter_singleton]; split_ifs with hmn
  · rw [Finset.sum_singleton, elementaryShiftAdjoint_monomial,
      ite_eq_left_iff.mpr fun h ↦ (h hβ).elim,
      show ((0 : Fin 2 → ℕ) + (n - m₀), r • Finsupp.single m₀ 1 - Finsupp.single m₀ 1) =
        (n - m₀, (r - 1) • Finsupp.single m₀ 1) from Prod.ext (zero_add _) (by
          ext u; by_cases hu : u = m₀ <;> simp [hu, Finsupp.smul_single]),
      show ((r • Finsupp.single m₀ (1 : ℕ)) m₀ : 𝕜) = (r : 𝕜) by simp [Finsupp.smul_single]]
    dsimp only; rw [mul_one]
  · exact Finset.sum_empty
private lemma spdeDerivAdj_exBetaBar0 {𝕜 : Type*} [Field 𝕜] (n : Fin 2 → ℕ) :
    spdeDerivAdj Unit 𝕜 n (monomial exBetaBar0 1) =
      (if ![1, 0] ≤ n then
        let γ₁ := tri (n - ![1, 0], 0) exW1 exWMm
        monomial γ₁ ((γ₁ ((), (n - ![1, 0], 0)) : 𝕜) / (multiFactorial (n - ![1, 0]) : 𝕜))
      else 0) +
      (if ![0, 1] ≤ n then
        let w' : CanonWord 1 := (n - ![0, 1], Finsupp.single ![0, 1] 1); let γ₂ := tri w' exW1 exW2
        monomial γ₂ ((γ₂ ((), w') : 𝕜) * (2 / (multiFactorial (n - ![0, 1]) : 𝕜))) else 0) := by
  classical
  obtain ⟨h12, _, _, h1m, h2m, _⟩ := exW_ne
  rw [spdeDerivAdj_monomial, support_triple ((Prod.mk_right_injective ()).ne h12)
      ((Prod.mk_right_injective ()).ne h1m) ((Prod.mk_right_injective ()).ne h2m),
    Finset.sum_insert (by simp [h12, h1m]), Finset.sum_insert (by simp [h2m]),
    Finset.sum_singleton, show exW1.2.support.filter (· ≤ n) = ∅ by simp [exW1],
    Finset.sum_empty, zero_add]; congr 1
  · have hw2 : exW2 = (0, 1 • Finsupp.single ![1, 0] 1) := by simp [exW2]
    have hb2 : 0 < exBetaBar0 ((), (0, 1 • Finsupp.single ![1, 0] 1)) := by
      rw [← hw2]; simp [Ne.symm h12, h2m]
    conv_lhs => rw [hw2]; dsimp only
    rw [sum_shiftAdj_nsmul_single n ![1, 0] one_ne_zero hb2, ← hw2]; split_ifs with hn1
    · dsimp only
      have hsub : exBetaBar0 - Finsupp.single ((), exW2) 1 +
          Finsupp.single ((), (n - ![1, 0], (1 - 1) • Finsupp.single ![1, 0] 1)) 1 =
          tri (n - ![1, 0], 0) exW1 exWMm := by
        simp only [tsub_self, zero_smul, exBetaBar0, tri]
        rw [add_right_comm _ (Finsupp.single ((), exW2) 1), add_tsub_cancel_right]; abel
      rw [hsub, show (1 - 1) • Finsupp.single (![1, 0] : Fin 2 → ℕ) 1 = 0 by simp, Nat.cast_one,
        mul_one_div]
    · rfl
  · have hbm : 0 < exBetaBar0 ((), exWMm) := by simp [Ne.symm h1m, Ne.symm h2m]
    have hwm : exWMm = (0, 2 • Finsupp.single ![0, 1] 1) := rfl
    conv_lhs => rw [hwm]; dsimp only
    rw [sum_shiftAdj_nsmul_single n ![0, 1] (by decide) hbm, ← hwm]; split_ifs with hn2
    · dsimp only
      rw [show (2 - 1) • Finsupp.single (![0, 1] : Fin 2 → ℕ) 1 = Finsupp.single ![0, 1] 1 by simp,
        show exBetaBar0 - Finsupp.single ((), exWMm) 1 +
            Finsupp.single ((), (n - ![0, 1], Finsupp.single ![0, 1] 1)) 1 =
          tri (n - ![0, 1], Finsupp.single ![0, 1] 1) exW1 exW2 by
          simp only [exBetaBar0, tri, add_tsub_cancel_right]; abel, Nat.cast_ofNat]
    · rfl

/-- Spatial adjoint `\bar{\partial}^{[0,1]}(z_{b_0} z_{[1,0]} z_{b_1 [0,1]^2}) =
z_{b_0} z_{[1,0]} z_{[0,1]^2}` in `d = 1`. -/
theorem spdePartialAdjPow_exSpde1 {R : Type*} [CommSemiring R] :
    let w₁ : CanonWord 1 := (![1, 0], 0); let w₂ : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w₃ : CanonWord 1 := (![0, 1], 2 • Finsupp.single ![0, 1] 1)
    let w_mm : CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    spdePartialAdjPow Unit R ![0, 1] (monomial
      (Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w₃) 1) 1) =
      monomial (Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 +
        Finsupp.single ((), w_mm) 1) 1 := by
  classical
  let βhat₁ : (Unit × CanonWord 1) →₀ ℕ := tri exW1 exW2 exW3
  change spdePartialAdjPow Unit R ![0, 1] (monomial βhat₁ 1) = monomial exBetaBar0 1
  obtain ⟨h12, h13, h23, h1m, h2m, _⟩ := exW_ne
  rw [show (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 by ext i; fin_cases i <;> rfl,
    spdePartialAdjPow_single, Function.iterate_one, spdePartialAdj_monomial,
    show βhat₁.support.filter (fun y ↦ 0 < y.2.1 1) = {((), exW3)} by
      rw [support_triple ((Prod.mk_right_injective ()).ne h12)
        ((Prod.mk_right_injective ()).ne h13) ((Prod.mk_right_injective ()).ne h23)]
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hy, hp⟩ ↦ by
          rcases hy with rfl | rfl | rfl <;> first | rfl | simp [exW1, exW2] at hp,
        by rintro rfl; exact ⟨Or.inr (Or.inr rfl), by decide⟩⟩,
    Finset.sum_singleton, elementaryShiftAdjoint_monomial,
    ite_eq_left_iff.mpr fun h ↦ (h (by simp [βhat₁, Ne.symm h13, Ne.symm h23])).elim,
    show (exW3.1 - Pi.single 1 1, exW3.2) = exWMm from
      Prod.ext (by ext i; fin_cases i <;> rfl) rfl,
    show βhat₁ - Finsupp.single ((), exW3) 1 + Finsupp.single ((), exWMm) 1 = exBetaBar0 by
      simp only [βhat₁, exBetaBar0, tri, add_tsub_cancel_right],
    show exBetaBar0 ((), exWMm) = 1 by simp [Ne.symm h1m, Ne.symm h2m],
    show exW3.1 1 = 1 from rfl]; norm_num

/-- Multi-index adjoint `\bar{D}^{([2,0])}(z_{b_0} z_{[1,0]} z_{[0,1]^2}) = 2 z_{b_0}^2
z_{[0,1]^2}` in `d = 1`. -/
theorem spdeDerivAdj_exSpde1_two_zero {𝕜 : Type*} [Field 𝕜] :
    let w₁ : CanonWord 1 := (![1, 0], 0); let w₂ : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w_mm : CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    spdeDerivAdj Unit 𝕜 ![2, 0] (monomial
      (Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w_mm) 1) 1) =
      monomial (2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w_mm) 1) 2 := by
  refine (spdeDerivAdj_exBetaBar0 ![2, 0]).trans ?_
  have hle1 : (![1, 0] : Fin 2 → ℕ) ≤ ![2, 0] := fun i ↦ by fin_cases i <;> decide
  have hnle2 : ¬ (![0, 1] : Fin 2 → ℕ) ≤ ![2, 0] := fun h ↦ by have := h 1; simp at this
  have h1m : exWMm ≠ exW1 := exW_ne.2.2.2.1.symm
  simp only [hle1, hnle2, ↓reduceIte, add_zero]
  rw [show (![2, 0] : Fin 2 → ℕ) - ![1, 0] = ![1, 0] by ext i; fin_cases i <;> rfl,
    show ((![1, 0] : Fin 2 → ℕ), (0 : (Fin 2 → ℕ) →₀ ℕ)) = exW1 from rfl,
    show tri exW1 exW1 exWMm = 2 • Finsupp.single ((), exW1) 1 + Finsupp.single ((), exWMm) 1 by
      rw [tri, two_nsmul],
    show (2 • Finsupp.single ((), exW1) 1 + Finsupp.single ((), exWMm) 1 :
      (Unit × CanonWord 1) →₀ ℕ) ((), exW1) = 2 by simp [h1m, Finsupp.smul_single],
    show multiFactorial (![1, 0] : Fin 2 → ℕ) = 1 by simp [multiFactorial_def, Fin.prod_univ_two]]
  norm_num; simp [exW1, exWMm]

/-- Multi-index adjoint `\bar{D}^{([1,1])}(z_{b_0} z_{[1,0]} z_{[0,1]^2}) =
z_{b_1} z_{b_0} z_{[0,1]^2} + 2 z_{b_0 [0,1]} z_{b_0} z_{[1,0]}` in `d = 1`. -/
theorem spdeDerivAdj_exSpde1_one_one {𝕜 : Type*} [Field 𝕜] :
    let w₁ : CanonWord 1 := (![1, 0], 0); let w₂ : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w_mm : CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    let w_b1 : CanonWord 1 := (![0, 1], 0)
    let w_b0m : CanonWord 1 := (![1, 0], Finsupp.single ![0, 1] 1)
    spdeDerivAdj Unit 𝕜 ![1, 1] (monomial
      (Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w_mm) 1) 1) =
      monomial (Finsupp.single ((), w_b1) 1 + Finsupp.single ((), w₁) 1 +
          Finsupp.single ((), w_mm) 1) 1 +
        monomial (Finsupp.single ((), w_b0m) 1 + Finsupp.single ((), w₁) 1 +
          Finsupp.single ((), w₂) 1) 2 := by
  let w_b1 : CanonWord 1 := (![0, 1], 0)
  let w_b0m : CanonWord 1 := (![1, 0], Finsupp.single ![0, 1] 1)
  have hb1_1 : exW1 ≠ w_b1 := cw_ne_fst 0 (by decide)
  have hb1_m : exWMm ≠ w_b1 := cw_ne_deg (by simp [Finsupp.smul_single])
  have hb0m_1 : exW1 ≠ w_b0m := cw_ne_deg (by simp)
  have hb0m_2 : exW2 ≠ w_b0m := cw_ne_fst 0 (by decide)
  refine (spdeDerivAdj_exBetaBar0 ![1, 1]).trans ?_
  have hle1 : (![1, 0] : Fin 2 → ℕ) ≤ ![1, 1] := fun i ↦ by fin_cases i <;> decide
  have hle2 : (![0, 1] : Fin 2 → ℕ) ≤ ![1, 1] := fun i ↦ by fin_cases i <;> decide
  simp only [hle1, hle2, ↓reduceIte]
  rw [show (![1, 1] : Fin 2 → ℕ) - ![1, 0] = ![0, 1] by ext i; fin_cases i <;> rfl,
    show (![1, 1] : Fin 2 → ℕ) - ![0, 1] = ![1, 0] by ext i; fin_cases i <;> rfl,
    show ((![0, 1] : Fin 2 → ℕ), (0 : (Fin 2 → ℕ) →₀ ℕ)) = w_b1 from rfl,
    show ((![1, 0] : Fin 2 → ℕ), Finsupp.single ![0, 1] 1) = w_b0m from rfl,
    show multiFactorial (![0, 1] : Fin 2 → ℕ) = 1 by simp [multiFactorial_def, Fin.prod_univ_two],
    show multiFactorial (![1, 0] : Fin 2 → ℕ) = 1 by simp [multiFactorial_def, Fin.prod_univ_two],
    show tri w_b1 exW1 exWMm ((), w_b1) = 1 by simp [hb1_1, hb1_m],
    show tri w_b0m exW1 exW2 ((), w_b0m) = 1 by simp [hb0m_1, hb0m_2]]
  norm_num; simp [exW1, exW2, exWMm, tri]

/-- Formal series check: for every `l : Fin 2 → ℕ`, the coefficient of `z_{b^l} z_{b_0}
z_{[0,1]^2}` in `spdeDerivAdjFamilySeries Unit 𝕜 ![1, 0] (z_{b_0} z_{[1,0]} z_{[0,1]^2})` equals
`2` when `l = ![1, 0]` and `1 / l!` otherwise. -/
theorem coeff_spdeDerivAdjFamilySeries_exSpde1 {𝕜 : Type*} [Field 𝕜] (l : Fin 2 → ℕ) :
    let w₁ : CanonWord 1 := (![1, 0], 0); let w₂ : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w_mm : CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    MvPowerSeries.coeff
      (Finsupp.single ((), (l, 0)) 1 + Finsupp.single ((), w₁) 1 + Finsupp.single ((), w_mm) 1)
      (spdeDerivAdjFamilySeries Unit 𝕜 ![1, 0] (monomial
        (Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 +
          Finsupp.single ((), w_mm) 1) 1)) =
      if l = ![1, 0] then 2 else 1 / (multiFactorial l : 𝕜) := by
  classical
  obtain ⟨_, _, _, h1m, h2m, _⟩ := exW_ne
  let γ0 : (Unit × CanonWord 1) →₀ ℕ := tri (l, 0) exW1 exWMm
  let s : Finset (Fin 2 → ℕ) := insert l (spdeDerivAdjFamilyBox (monomial exBetaBar0 (1 : 𝕜)) γ0)
  change MvPowerSeries.coeff γ0
    (spdeDerivAdjFamilySeries Unit 𝕜 ![1, 0] (monomial exBetaBar0 1)) = _
  rw [coeff_spdeDerivAdjFamilySeries_eq_sum_of_subset ![1, 0] _ γ0 (Finset.subset_insert l _)]
  have hlm : ((l, (0 : (Fin 2 → ℕ) →₀ ℕ)) : CanonWord 1) ≠ exWMm :=
    cw_ne_deg (by simp [Finsupp.smul_single])
  have hterm (l' : Fin 2 → ℕ) : MvPowerSeries.coeff γ0
      ((spdeDerivAdj Unit 𝕜 (![1, 0] + l') (monomial exBetaBar0 1)).toMvPowerSeries) =
      if l' = l then (if l = ![1, 0] then 2 else 1 / (multiFactorial l : 𝕜)) else 0 := by
    change (spdeDerivAdj Unit 𝕜 (![1, 0] + l') (monomial exBetaBar0 1)).coeff γ0 = _
    have hle1 : (![1, 0] : Fin 2 → ℕ) ≤ ![1, 0] + l' := fun _ ↦ Nat.le_add_right _ _
    have hsub1 : (![1, 0] + l') - ![1, 0] = l' := by
      ext i; fin_cases i <;> [change 1 + l' 0 - 1 = l' 0; change 0 + l' 1 - 0 = l' 1] <;> omega
    rw [spdeDerivAdj_exBetaBar0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    refine (congrArg (_ + ·) (?_ : _ = (0 : 𝕜))).trans ?_
    · split_ifs with hle2
      · dsimp only; rw [coeff_monomial]; exact ite_eq_right_iff.mpr fun heq ↦ by
          generalize hw' : ((![1, 0] + l') - ![0, 1], Finsupp.single ![0, 1] 1) = w' at heq
          have hw'm : w' ≠ exWMm := hw' ▸ cw_ne_deg (by simp [Finsupp.smul_single])
          have hc := congrArg (fun δ : (Unit × CanonWord 1) →₀ ℕ ↦ δ ((), exWMm)) heq
          simp [γ0, hlm, h1m, h2m, hw'm] at hc
      · simp
    · rw [add_zero, ite_eq_left_iff.mpr fun h ↦ (h hle1).elim]; dsimp only
      rw [hsub1, coeff_monomial]
      by_cases hll : l' = l
      · subst l'; simp only [γ0, ↓reduceIte]
        by_cases hl10 : l = ![1, 0]
        · subst hl10; simp only [↓reduceIte,
            show ((![1, 0] : Fin 2 → ℕ), (0 : (Fin 2 → ℕ) →₀ ℕ)) = exW1 from rfl,
            show tri exW1 exW1 exWMm ((), exW1) = 2 by simp [Ne.symm h1m],
            show multiFactorial (![1, 0] : Fin 2 → ℕ) = 1 by
              simp [multiFactorial_def, Fin.prod_univ_two]]; norm_num
        · have hl1 : exW1 ≠ (l, 0) := fun e ↦ hl10 (Prod.ext_iff.mp e.symm).1
          simp only [hl10, ↓reduceIte,
            show tri (l, 0) exW1 exWMm ((), (l, 0)) = 1 by simp [hl1, Ne.symm hlm], Nat.cast_one]
      · simp only [hll, ↓reduceIte]
        exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hll (Prod.ext_iff.mp (Prod.ext_iff.mp
          ((Finsupp.single_left_inj one_ne_zero).mp
            (add_right_cancel (add_right_cancel heq)))).2).1)
  simp_rw [hterm]; rw [Finset.sum_ite_eq' s l]; simp [s]

end FormalSeriesAndExample

end Papers.arxiv_2405_11314.Spde
