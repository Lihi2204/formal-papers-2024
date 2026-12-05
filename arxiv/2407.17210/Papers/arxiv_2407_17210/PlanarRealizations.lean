module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.CountingInvariants
public import Mathlib.Data.ZMod.Defs

/-!
# Canonical Realizations of Diamond, Subdiamond, and Sporadic Configurations

Formalization of Section 4 canonical realizations for $D_{p,q}$, $I_{p,q}$, and $S_6$, the
identity $\mathscr{K}^2(I_{p,q}) = \mathscr{K}^2(D_{p,q})$ for $p, q > 0$, and the automorphism
group $\mathrm{Aut}(S_6) \cong \mathbb{Z}/3\mathbb{Z}$ from Carles Cardó, *Convex hull lattices
point generated* (`arXiv:2407.17210v1`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

section Helpers

private def configIsoOfEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} {ι : Type*}
    (eX : ι ≃ X) (eY : ι ≃ Y)
    (h : ∀ (A : Set X) (k : ι),
      eX k ∈ rchOperator X A ↔ eY k ∈ rchOperator Y ((eX.symm.trans eY) '' A)) :
    ConfigIso X Y where
  toEquiv := eX.symm.trans eY
  map_rchOperator' A := by
    ext y
    obtain ⟨k, rfl⟩ := eY.surjective y
    simp only [Equiv.trans_apply, mem_image]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨eX k, (h A k).mpr hy, by simp⟩⟩
    obtain ⟨j, rfl⟩ := eX.surjective x
    have hjk : j = k := eY.injective (by simpa using hxy)
    subst hjk
    exact (h A j).mp hx

private lemma configIsoOfEquiv_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} {ι : Type*}
    (eX : ι ≃ X) (eY : ι ≃ Y)
    (h : ∀ (A : Set X) (k : ι),
      eX k ∈ rchOperator X A ↔ eY k ∈ rchOperator Y ((eX.symm.trans eY) '' A)) (x : X) :
    configIsoOfEquiv eX eY h x = eY (eX.symm x) := by
  delta configIsoOfEquiv
  rw [ConfigIso.mk_apply]
  rfl

private lemma mem_val_image_equiv {E F : Type*} {X : Set E} {Y : Set F} {ι : Type*}
    (eX : ι ≃ X) (eY : ι ≃ Y) (k : ι) (A : Set X) :
    (eY k).1 ∈ Subtype.val '' ((eX.symm.trans eY) '' A) ↔ (eX k).1 ∈ Subtype.val '' A := by
  simp only [mem_image, Subtype.coe_inj, Equiv.trans_apply]
  refine ⟨fun ⟨_, ⟨x, hxA, hxy⟩, hyk⟩ ↦ ?_, fun ⟨x, hxA, hxk⟩ ↦ ?_⟩
  · have hkx : eX.symm x = k := eY.injective (hxy.trans hyk)
    exact ⟨x, hxA, by rw [← hkx, eX.apply_symm_apply]⟩
  · subst hxk
    exact ⟨eY k, ⟨eX k, hxA, by simp⟩, rfl⟩

lemma isStrictCollinearChain_stdAxis (n : ℕ) (offset : ℝ) :
    IsStrictCollinearChain (fun k : Fin n ↦ planePt ((k : ℝ) - offset) 0) := by
  rw [isStrictCollinearChain_iff]
  refine ⟨planePt (-offset) 0, planePt 1 0, fun k ↦ (k : ℝ), ?_,
    fun _ _ h ↦ Nat.cast_lt.mpr h, fun k ↦ PiLp.ext fun m ↦ by
      fin_cases m <;> simp [sub_eq_add_neg, add_comm]⟩
  intro h0
  have h := congrArg (fun u : EuclideanPlane ↦ u 0) h0
  simp only [planePt_apply_zero, PiLp.zero_apply] at h; norm_num at h

lemma not_collinear_of_det_ne_zero {a b c : EuclideanPlane}
    (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set EuclideanPlane) := by
  intro hcol
  have hab : a ≠ b := fun heq ↦ h (by rw [heq]; ring)
  have hp := (collinear_insert_pair_iff hab).mp hcol
  simp only [perpLin_apply, PiLp.sub_apply] at hp
  exact h (by linarith)

lemma exists_weights_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (v : Fin n → E) {S : Set E} (hS : S ⊆ range v) {x : E}
    (hx : x ∈ convexHull ℝ S) : ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i, v i ∉ S → w i = 0) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  obtain ⟨ι, _, w₀, z₀, hw₀, hsum₀, hz₀, hcomb₀⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let idx : ι → Fin n := fun k ↦ Classical.choose (hS (hz₀ k))
  have hidx : ∀ k, v (idx k) = z₀ k := fun k ↦ Classical.choose_spec (hS (hz₀ k))
  refine ⟨fun i ↦ ∑ k with idx k = i, w₀ k, fun _ ↦ Finset.sum_nonneg fun k _ ↦ hw₀ k,
    fun i hi ↦ Finset.sum_eq_zero fun k hk ↦
      absurd ((Finset.mem_filter.mp hk).2 ▸ hidx k ▸ hz₀ k) hi,
    by rw [Finset.sum_fiberwise, hsum₀], ?_⟩
  simp_rw [Finset.sum_smul]
  have hc (i : Fin n) :
      ∑ k with idx k = i, w₀ k • v i = ∑ k with idx k = i, w₀ k • z₀ k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [← (Finset.mem_filter.mp hk).2, hidx k]
  simp_rw [hc]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), hcomb₀]

lemma notMem_convexHull_of_linear_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {S : Set E} {p : E} {c : ℝ} (hS : ∀ q ∈ S, ℓ q ≤ c) (hp : c < ℓ p) :
    p ∉ convexHull ℝ S := fun h ↦
  hp.not_ge (convexHull_min (fun q hq ↦ hS q hq) ((convex_Iic c).linear_preimage ℓ) h)

/-- A configuration isomorphism `X ≃ Y` induces a group isomorphism `ConfigAut X ≃* ConfigAut Y`
by conjugation. -/
def ConfigIso.autMulEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (φ : ConfigIso X Y) :
    ConfigAut X ≃* ConfigAut Y where
  toFun f := φ.symm.trans (f.trans φ)
  invFun g := φ.trans (g.trans φ.symm)
  left_inv f := by apply ConfigIso.ext; intro x; simp
  right_inv g := by apply ConfigIso.ext; intro y; simp
  map_mul' f₁ f₂ := by apply ConfigIso.ext; intro y; simp

end Helpers

/-! ### Canonical realizations of $D_{p,q}$ and $I_{p,q}$, and $I_{p,q}$ lattice equality -/

section DiamondRealizations

private noncomputable def diamondIndexEquiv {p q : ℕ} {D : Set EuclideanPlane} {c : EuclideanPlane}
    (z : Fin (p + q + 1) → EuclideanPlane) (s s' : EuclideanPlane)
    (hz : IsStrictCollinearChain z) (hc : c = z ⟨p, by omega⟩)
    (hs : ¬ Collinear ℝ (insert s (range z))) (hs' : ¬ Collinear ℝ (insert s' (range z)))
    (hinter : segment ℝ s s' ∩ segment ℝ (z ⟨0, by omega⟩) (z ⟨p + q, by omega⟩) = {c})
    (hD : D = insert s (insert s' (range z))) : Bool ⊕ Fin (p + q + 1) ≃ D := by
  have hs_not : s ∉ range z := fun hm ↦
    hs (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
  have hs'_not : s' ∉ range z := fun hm ↦
    hs' (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
  have hss' : s ≠ s' := by
    rintro rfl
    have hm := (hinter.symm ▸ mem_singleton c).1
    rw [segment_same] at hm
    exact hs_not (hm ▸ hc ▸ ⟨⟨p, by omega⟩, rfl⟩)
  let f : Bool ⊕ Fin (p + q + 1) → D := fun x ↦ match x with
    | .inl true => ⟨s, hD ▸ mem_insert _ _⟩
    | .inl false => ⟨s', hD ▸ Or.inr (mem_insert _ _)⟩
    | .inr i => ⟨z i, hD ▸ Or.inr (Or.inr ⟨i, rfl⟩)⟩
  have hf_inj : Function.Injective f := by
    rintro ((_ | _) | i₁) ((_ | _) | i₂) h <;> simp only [f, Subtype.mk.injEq] at h
    · rfl
    · exact absurd h hss'.symm
    · exact absurd ⟨i₂, h.symm⟩ hs'_not
    · exact absurd h hss'
    · rfl
    · exact absurd ⟨i₂, h.symm⟩ hs_not
    · exact absurd ⟨i₁, h⟩ hs'_not
    · exact absurd ⟨i₁, h⟩ hs_not
    · exact congrArg Sum.inr (hz.injective h)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rcases (hD ▸ hy : y ∈ insert s (insert s' (range z))) with rfl | rfl | ⟨i, rfl⟩
    exacts [⟨.inl true, rfl⟩, ⟨.inl false, rfl⟩, ⟨.inr i, rfl⟩]
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

private lemma rchOperator_diamond_iff {p q : ℕ} {D : Set EuclideanPlane} {c : EuclideanPlane}
    (hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)))
    (z : Fin (p + q + 1) → EuclideanPlane) (s s' : EuclideanPlane)
    (hz : IsStrictCollinearChain z) (hc : c = z ⟨p, by omega⟩)
    (hs : ¬ Collinear ℝ (insert s (range z))) (hs' : ¬ Collinear ℝ (insert s' (range z)))
    (hinter : segment ℝ s s' ∩ segment ℝ (z ⟨0, by omega⟩) (z ⟨p + q, by omega⟩) = {c})
    (hD : D = insert s (insert s' (range z)))
    (A : Set D) (idx : Bool ⊕ Fin (p + q + 1)) :
    diamondIndexEquiv z s s' hz hc hs hs' hinter hD idx ∈ rchOperator D A ↔
      match idx with
      | .inl true => s ∈ Subtype.val '' A
      | .inl false => s' ∈ Subtype.val '' A
      | .inr k =>
        ∃ i ∈ {m : Fin (p + q + 1) |
          z m ∈ Subtype.val '' A ∨
            (m = ⟨p, by omega⟩ ∧ s ∈ Subtype.val '' A ∧ s' ∈ Subtype.val '' A)},
        ∃ j ∈ {m : Fin (p + q + 1) |
          z m ∈ Subtype.val '' A ∨
            (m = ⟨p, by omega⟩ ∧ s ∈ Subtype.val '' A ∧ s' ∈ Subtype.val '' A)},
        i ≤ k ∧ k ≤ j := by
  classical
  let e := diamondIndexEquiv z s s' hz hc hs hs' hinter hD
  let S := Subtype.val '' A
  let jp : Fin (p + q + 1) := ⟨p, by omega⟩
  let idxSet : Set (Fin (p + q + 1)) := {i | z i ∈ S ∨ (i = jp ∧ s ∈ S ∧ s' ∈ S)}
  change e idx ∈ rchOperator D A ↔
    match idx with
    | .inl true => s ∈ S
    | .inl false => s' ∈ S
    | .inr k => ∃ i ∈ idxSet, ∃ j ∈ idxSet, i ≤ k ∧ k ≤ j
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  let j0 : Fin (p + q + 1) := ⟨0, by omega⟩
  let jN : Fin (p + q + 1) := ⟨p + q, by omega⟩
  have h0N : z j0 ≠ z jN := fun h ↦ absurd (Fin.mk.inj (hz.injective h)) (by omega)
  have hs_not : s ∉ range z := fun hm ↦
    hs (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
  have hs'_not : s' ∉ range z := fun hm ↦
    hs' (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
  have hcs : c ≠ s := fun h ↦ hs_not (h ▸ hc ▸ ⟨jp, rfl⟩)
  have hcs' : c ≠ s' := fun h ↦ hs'_not (h ▸ hc ▸ ⟨jp, rfl⟩)
  have hc_seg : c ∈ segment ℝ s s' := (hinter.symm ▸ mem_singleton c).1
  have hc_open : c ∈ openSegment ℝ s s' := openSegment_eq_image_lineMap ℝ s s' ▸
    Sbtw.mem_image_Ioo ⟨mem_segment_iff_wbtw.mp hc_seg, hcs, hcs'⟩
  let φ : EuclideanPlane →ₗ[ℝ] ℝ := perpLin (z jN - z j0)
  have hφ_ax (i : Fin (p + q + 1)) : φ (z i - z j0) = 0 :=
    (mem_affineSpan_pair_iff_perpLin h0N).mp
      (hz.collinear_range.mem_affineSpan_of_mem_of_ne ⟨j0, rfl⟩ ⟨jN, rfl⟩ ⟨i, rfl⟩ h0N)
  have hφs_nz : φ (s - z j0) ≠ 0 := fun h0 ↦ hs <|
    (collinear_affineSpan_pair (z j0) (z jN)).subset fun u hu ↦ by
      rcases hu with rfl | ⟨i, rfl⟩
      · exact (mem_affineSpan_pair_iff_perpLin h0N).mpr h0
      · exact hz.collinear_range.mem_affineSpan_of_mem_of_ne ⟨j0, rfl⟩ ⟨jN, rfl⟩ ⟨i, rfl⟩ h0N
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, ht₀_eq⟩ := (openSegment_eq_image ℝ s s').subset hc_open
  dsimp only at ht₀_eq
  have hφ_comb : (1 - t₀) * φ (s - z j0) + t₀ * φ (s' - z j0) = 0 := by
    have h0 : φ (c - z j0) = 0 := hc ▸ hφ_ax jp
    rwa [← ht₀_eq, show (1 - t₀) • s + t₀ • s' - z j0 =
        (1 - t₀) • (s - z j0) + t₀ • (s' - z j0) by module,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
  have hφs' : φ (s' - z j0) = -((1 - t₀) / t₀) * φ (s - z j0) := by
    field_simp [ht₀_pos.ne']; linarith
  have hopp : φ (s - z j0) * φ (s' - z j0) < 0 := by
    rw [hφs']; nlinarith [div_pos (sub_pos.mpr ht₀_lt) ht₀_pos, sq_pos_of_ne_zero hφs_nz]
  have hsep_star {u v : EuclideanPlane} (huv : φ (u - z j0) * φ (v - z j0) < 0)
      (hSu : ∀ w ∈ S, w = u ∨ w = v ∨ ∃ i, w = z i) (hu_not : u ∉ S) :
      u ∉ convexHull ℝ S := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt huv)) with hneg | hpos
    · refine notMem_convexHull_of_linear_lt (-φ) (c := -φ (z j0)) (fun w hw ↦ ?_) (by
        simp only [LinearMap.neg_apply, neg_lt_neg_iff]
        have : φ (u - z j0) = φ u - φ (z j0) := map_sub φ u (z j0); linarith)
      rcases hSu w hw with rfl | rfl | ⟨i, rfl⟩
      · exact absurd hw hu_not
      · simp only [LinearMap.neg_apply, neg_le_neg_iff]
        have : φ (w - z j0) = φ w - φ (z j0) := map_sub φ w (z j0); nlinarith
      · simp only [LinearMap.neg_apply, neg_le_neg_iff]
        have h0 := hφ_ax i; rw [map_sub] at h0; linarith
    · refine notMem_convexHull_of_linear_lt φ (c := φ (z j0)) (fun w hw ↦ ?_) (by
        have : φ (u - z j0) = φ u - φ (z j0) := map_sub φ u (z j0); linarith)
      rcases hSu w hw with rfl | rfl | ⟨i, rfl⟩
      · exact absurd hw hu_not
      · have : φ (w - z j0) = φ w - φ (z j0) := map_sub φ w (z j0); nlinarith
      · have h0 := hφ_ax i; rw [map_sub] at h0; linarith
  have hS_cases (w : EuclideanPlane) (hw : w ∈ S) : w = s ∨ w = s' ∨ ∃ i, w = z i := by
    obtain ⟨q, _, rfl⟩ := hw
    have hqD : q.1 ∈ insert s (insert s' (range z)) := hD ▸ q.2
    rcases hqD with h | h | ⟨i, hi⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨i, hi.symm⟩)]
  cases idx with
  | inl b =>
    cases b
    · -- `s'`
      have he : (e (.inl false)).1 = s' := rfl
      rw [mem_rchOperator_iff, he]
      refine ⟨fun h ↦ by_contra fun hn ↦ ?_, fun h ↦ subset_convexHull ℝ S h⟩
      exact hsep_star (mul_comm (φ (s - z j0)) _ ▸ hopp)
        (fun w hw ↦ by rcases hS_cases w hw with h1 | h1 | h1 <;> tauto) hn h
    · -- `s`
      have he : (e (.inl true)).1 = s := rfl
      rw [mem_rchOperator_iff, he]
      exact ⟨fun h ↦ by_contra fun hn ↦ hsep_star hopp hS_cases hn h,
        fun h ↦ subset_convexHull ℝ S h⟩
  | inr k =>
    have he : (e (.inr k)).1 = z k := rfl
    rw [mem_rchOperator_iff, he]
    obtain ⟨p₀, v₀, tf, hv₀, htf, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    constructor
    · intro hzk
      let pts : Fin (p + q + 3) → EuclideanPlane :=
        Fin.cases s (Fin.cases s' z)
      have hsub : S ⊆ range pts := fun w hw ↦ by
        rcases hS_cases w hw with rfl | rfl | ⟨i, rfl⟩
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨i.succ.succ, rfl⟩]
      obtain ⟨w, hw0, hwout, hwsum, hwcomb⟩ := exists_weights_fin pts hsub hzk
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hwsum hwcomb
      simp only [pts, Fin.cases_zero, Fin.cases_succ] at hwcomb
      let α := w 0; let β := w 1; let γ : Fin (p + q + 1) → ℝ := fun i ↦ w i.succ.succ
      have hsum_all : α + β + ∑ i, γ i = 1 := by dsimp [α, β, γ]; rw [add_assoc]; exact hwsum
      have hcomb_all : α • s + β • s' + ∑ i, γ i • z i = z k := by
        dsimp [α, β, γ]; simpa [add_assoc] using hwcomb
      have hφ_ab : α * φ (s - z j0) + β * φ (s' - z j0) = 0 := by
        have hsub_z : α • (s - z j0) + β • (s' - z j0) + ∑ i, γ i • (z i - z j0) =
            z k - z j0 := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          calc α • s - α • z j0 + (β • s' - β • z j0) +
                ((∑ i, γ i • z i) - (∑ i, γ i) • z j0)
              = (α • s + β • s' + ∑ i, γ i • z i) - (α + β + ∑ i, γ i) • z j0 := by module
            _ = z k - z j0 := by rw [hcomb_all, hsum_all, one_smul]
        have hm := congrArg φ hsub_z
        simp only [map_add, map_smul, map_sum, smul_eq_mul, hφ_ax, mul_zero,
          Finset.sum_const_zero, add_zero] at hm
        exact hm
      let γ' : Fin (p + q + 1) → ℝ := fun i ↦ γ i + if i = jp then α + β else 0
      have hγ'_nonneg (i) : 0 ≤ γ' i := by
        dsimp [γ', γ, α, β]; split_ifs <;> linarith [hw0 i.succ.succ, hw0 0, hw0 1]
      have hγ'_sum : ∑ i, γ' i = 1 := by
        simp only [γ', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      have hαβ_eq : α • s + β • s' = (α + β) • z jp := by
        rcases eq_or_lt_of_le (add_nonneg (hw0 0) (hw0 1) : 0 ≤ α + β) with h0 | hpos
        · have hα0 : α = 0 := by linarith [hw0 0, hw0 1]
          have hβ0 : β = 0 := by linarith [hw0 0, hw0 1]
          simp [hα0, hβ0]
        · have hdiff : φ (s' - z j0) - φ (s - z j0) ≠ 0 := fun hd ↦ hφs_nz <| by
            rw [sub_eq_zero.mp hd] at hφ_comb; linarith
          have h1 : (β / (α + β) - t₀) * (φ (s' - z j0) - φ (s - z j0)) = 0 := by
            field_simp [hpos.ne']; nlinarith [hφ_comb, hφ_ab]
          have hβ_eq : β / (α + β) = t₀ := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdiff)
          have hα_eq : α / (α + β) = 1 - t₀ := by
            rw [← hβ_eq]; field_simp [hpos.ne']; ring
          rw [← hc, ← ht₀_eq, smul_add, smul_smul, smul_smul, ← hα_eq, ← hβ_eq,
            mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
      have hγ'_comb : ∑ i, γ' i • z i = z k := by
        simp only [γ', add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← add_smul, ← hαβ_eq, add_comm (∑ i, γ i • z i), hcomb_all]
      have hγ'_supp (i) (hi : i ∉ idxSet) : γ' i = 0 := by
        have hzi : z i ∉ S := fun hm ↦ hi (Or.inl hm)
        have hγ0 : γ i = 0 := hwout i.succ.succ (by change z i ∉ S; exact hzi)
        dsimp [γ']; rw [hγ0, zero_add]
        split_ifs with hijp
        · subst hijp
          have hnot_both : ¬ (s ∈ S ∧ s' ∈ S) := fun hb ↦ hi (Or.inr ⟨rfl, hb⟩)
          rcases not_and_or.mp hnot_both with hsS | hs'S
          · have hα0 : α = 0 := hwout 0 (by change s ∉ S; exact hsS)
            have hβ0 : β = 0 := by
              rw [hα0, zero_mul, zero_add] at hφ_ab
              exact (mul_eq_zero.mp hφ_ab).resolve_right (right_ne_zero_of_mul hopp.ne)
            linarith
          · have hβ0 : β = 0 := hwout 1 (by change s' ∉ S; exact hs'S)
            have hα0 : α = 0 := by
              rw [hβ0, zero_mul, add_zero] at hφ_ab
              exact (mul_eq_zero.mp hφ_ab).resolve_right hφs_nz
            linarith
        · rfl
      have htf_eq : ∑ i, γ' i * tf i = tf k := by
        have hline : p₀ + (∑ i, γ' i * tf i) • v₀ = p₀ + tf k • v₀ := by
          calc p₀ + (∑ i, γ' i * tf i) • v₀
              = (∑ i, γ' i) • p₀ + ∑ i, (γ' i * tf i) • v₀ := by
                rw [hγ'_sum, one_smul, Finset.sum_smul]
            _ = ∑ i, γ' i • (p₀ + tf i • v₀) := by
                simp_rw [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
            _ = z k := by simp_rw [← hz_eq]; exact hγ'_comb
            _ = p₀ + tf k • v₀ := hz_eq k
        exact line_coord_unique hv₀ hline
      obtain ⟨m₀, hm₀⟩ : ∃ m, 0 < γ' m := by_contra fun hno ↦ by
        push Not at hno
        have : ∑ i, γ' i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hγ'_nonneg i)
        linarith
      have hi_ex : ∃ i ∈ idxSet, i ≤ k := by_contra fun hno ↦ by
        push Not at hno
        have hlt : ∑ i, γ' i * tf k < ∑ i, γ' i * tf i := Finset.sum_lt_sum
          (fun i _ ↦ if hi : i ∈ idxSet then
              mul_le_mul_of_nonneg_left (htf (hno i hi)).le (hγ'_nonneg i)
            else by simp [hγ'_supp i hi])
          ⟨m₀, Finset.mem_univ _, mul_lt_mul_of_pos_left
            (htf (hno m₀ (by_contra fun hn ↦ hm₀.ne' (hγ'_supp m₀ hn)))) hm₀⟩
        rw [← Finset.sum_mul, hγ'_sum, one_mul, htf_eq] at hlt; exact lt_irrefl _ hlt
      have hj_ex : ∃ j ∈ idxSet, k ≤ j := by_contra fun hno ↦ by
        push Not at hno
        have hlt : ∑ i, γ' i * tf i < ∑ i, γ' i * tf k := Finset.sum_lt_sum
          (fun i _ ↦ if hi : i ∈ idxSet then
              mul_le_mul_of_nonneg_left (htf (hno i hi)).le (hγ'_nonneg i)
            else by simp [hγ'_supp i hi])
          ⟨m₀, Finset.mem_univ _, mul_lt_mul_of_pos_left
            (htf (hno m₀ (by_contra fun hn ↦ hm₀.ne' (hγ'_supp m₀ hn)))) hm₀⟩
        rw [← Finset.sum_mul, hγ'_sum, one_mul, htf_eq] at hlt; exact lt_irrefl _ hlt
      obtain ⟨i, hi, hik⟩ := hi_ex
      obtain ⟨j, hj, hkj⟩ := hj_ex
      exact ⟨i, hi, j, hj, hik, hkj⟩
    · rintro ⟨i, hi, j, hj, hik, hkj⟩
      have hmem_idx {m : Fin (p + q + 1)} (hm : m ∈ idxSet) : z m ∈ convexHull ℝ S := by
        rcases hm with hmS | ⟨rfl, hsS, hs'S⟩
        · exact subset_convexHull ℝ S hmS
        · exact hc ▸ (convex_convexHull ℝ S).segment_subset
            (subset_convexHull ℝ S hsS) (subset_convexHull ℝ S hs'S) hc_seg
      have hw : Wbtw ℝ (z i) (z k) (z j) := by
        rw [hz_eq i, hz_eq k, hz_eq j, wbtw_strictMono_line_iff hv₀ htf]
        exact Or.inl ⟨hik, hkj⟩
      exact (convex_convexHull ℝ S).segment_subset (hmem_idx hi) (hmem_idx hj) hw.mem_segment

/-- Any diamond configuration with center `c` admits a configuration isomorphism onto
`stdDiamond p q` mapping `c` to `planePt 0 0`. -/
theorem IsDiamondConfigWithCenter.exists_configIso_stdDiamond {p q : ℕ}
    {D : Set EuclideanPlane} {c : EuclideanPlane} (hD : IsDiamondConfigWithCenter p q D c) :
    ∃ (f : ConfigIso D (stdDiamond p q)) (hc : c ∈ D), (f ⟨c, hc⟩).1 = planePt 0 0 := by
  have hstd := isDiamondConfigWithCenter_stdDiamond
    (p := p) (q := q) (by rw [isDiamondConfigWithCenter_iff] at hD; exact hD.1)
  rw [isDiamondConfigWithCenter_iff] at hD hstd
  rcases hD with ⟨hpq, z, s, s', hz, hc, hs, hs', hinter, hD_eq⟩
  let z_std : Fin (p + q + 1) → EuclideanPlane := fun i ↦ planePt ((i : ℝ) - p) 0
  have hz_std : IsStrictCollinearChain z_std := isStrictCollinearChain_stdAxis (p + q + 1) p
  have hc_std : planePt 0 0 = z_std ⟨p, by omega⟩ := by simp [z_std]
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : 0 < p + q)
  have hnc_std (y : ℝ) (hy : y ≠ 0) : ¬ Collinear ℝ (insert (planePt 0 y) (range z_std)) := by
    intro hcol
    refine not_collinear_of_det_ne_zero (a := planePt (-(p : ℝ)) 0)
      (b := planePt (q : ℝ) 0) (c := planePt 0 y)
      (by simp only [planePt_apply_zero, planePt_apply_one]; intro h
          exact (mul_eq_zero.mp (by linarith : ((p : ℝ) + q) * y = 0)).elim hpq_pos.ne' hy)
      (hcol.subset fun x hx ↦ ?_)
    rcases hx with rfl | rfl | rfl
    · exact Or.inr ⟨⟨0, by omega⟩, by simp [z_std]⟩
    · exact Or.inr ⟨⟨p + q, by omega⟩, by simp [z_std, Nat.cast_add]⟩
    · exact Or.inl rfl
  have hinter_std :
      segment ℝ (planePt 0 1) (planePt 0 (-1)) ∩
        segment ℝ (z_std ⟨0, by omega⟩) (z_std ⟨p + q, by omega⟩) = {planePt 0 0} := by
    ext w; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, _, rfl⟩, ⟨u, _, hwu⟩⟩
      have h1 := congrArg (fun v : EuclideanPlane ↦ v 1) hwu
      simp only [z_std, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_one] at h1
      have ht : t = 1 / 2 := by linarith
      exact PiLp.ext fun k ↦ by fin_cases k <;> simp [ht]; norm_num
    · rintro rfl
      exact ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num⟩,
        ⟨(p : ℝ) / ((p : ℝ) + (q : ℝ)),
          ⟨div_nonneg (Nat.cast_nonneg p) hpq_pos.le,
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) hpq_pos.le⟩,
          PiLp.ext fun k ↦ by
            fin_cases k
            · simp only [z_std, Fin.zero_eta, Fin.val_zero, Nat.cast_zero, PiLp.add_apply,
                PiLp.smul_apply, smul_eq_mul, planePt_apply_zero, Nat.cast_add]
              field_simp [hpq_pos.ne']
              ring
            · simp [z_std]⟩⟩
  let eX := diamondIndexEquiv z s s' hz hc hs hs' hinter hD_eq
  let eY := diamondIndexEquiv z_std (planePt 0 1) (planePt 0 (-1)) hz_std hc_std
    (hnc_std 1 one_ne_zero) (hnc_std (-1) (by norm_num)) hinter_std (stdDiamond_def p q)
  let f : ConfigIso D (stdDiamond p q) := configIsoOfEquiv eX eY fun A idx ↦ by
    rw [rchOperator_diamond_iff hpq z s s' hz hc hs hs' hinter hD_eq A idx,
      rchOperator_diamond_iff hpq z_std (planePt 0 1) (planePt 0 (-1)) hz_std hc_std
        (hnc_std 1 one_ne_zero) (hnc_std (-1) (by norm_num)) hinter_std (stdDiamond_def p q)
        ((eX.symm.trans eY) '' A) idx]
    have hs_iff : planePt 0 1 ∈ Subtype.val '' ((eX.symm.trans eY) '' A) ↔
        s ∈ Subtype.val '' A := mem_val_image_equiv eX eY (.inl true) A
    have hs'_iff : planePt 0 (-1) ∈ Subtype.val '' ((eX.symm.trans eY) '' A) ↔
        s' ∈ Subtype.val '' A := mem_val_image_equiv eX eY (.inl false) A
    have hz_iff (i : Fin (p + q + 1)) :
        z_std i ∈ Subtype.val '' ((eX.symm.trans eY) '' A) ↔ z i ∈ Subtype.val '' A :=
      mem_val_image_equiv eX eY (.inr i) A
    cases idx with
    | inl b => cases b <;> [exact hs'_iff.symm; exact hs_iff.symm]
    | inr k =>
      have hidx (i : Fin (p + q + 1)) :
          (z i ∈ Subtype.val '' A ∨
              i = ⟨p, by omega⟩ ∧ s ∈ Subtype.val '' A ∧ s' ∈ Subtype.val '' A) ↔
            (z_std i ∈ Subtype.val '' ((eX.symm.trans eY) '' A) ∨
              i = ⟨p, by omega⟩ ∧
                planePt 0 1 ∈ Subtype.val '' ((eX.symm.trans eY) '' A) ∧
                planePt 0 (-1) ∈ Subtype.val '' ((eX.symm.trans eY) '' A)) := by
        rw [hz_iff, hs_iff, hs'_iff]
      simp_rw [hidx]
  have hcD : c ∈ D := hD_eq ▸ hc ▸ Or.inr (Or.inr ⟨⟨p, by omega⟩, rfl⟩)
  have hfc : (f ⟨c, hcD⟩).1 = planePt 0 0 := by
    have h1 : (⟨c, hcD⟩ : D) = eX (.inr ⟨p, by omega⟩) := Subtype.ext hc
    rw [h1]
    dsimp only [f]
    rw [configIsoOfEquiv_apply, eX.symm_apply_apply]
    exact hc_std.symm
  exact ⟨f, hcD, hfc⟩

/-- Every diamond configuration $D_{p,q}$ is equivalent to `stdDiamond p q`. -/
theorem IsDiamondConfig.configEquiv_stdDiamond {p q : ℕ} {X : Set EuclideanPlane}
    (h : IsDiamondConfig p q X) : ConfigEquiv X (stdDiamond p q) := by
  rw [isDiamondConfig_iff] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨f, _, _⟩ := hc.exists_configIso_stdDiamond
  exact configEquiv_def.mpr ⟨f⟩

/-- Every subdiamond configuration $I_{p,q}$ is equivalent to `stdSubdiamond p q`. -/
theorem IsSubdiamondConfig.configEquiv_stdSubdiamond {p q : ℕ} {X : Set EuclideanPlane}
    (h : IsSubdiamondConfig p q X) : ConfigEquiv X (stdSubdiamond p q) := by
  rw [isSubdiamondConfig_iff] at h
  rcases h with ⟨D, c, hD, rfl⟩
  obtain ⟨f, hcD, hfc⟩ := hD.exists_configIso_stdDiamond
  rw [configEquiv_def, stdSubdiamond_def]
  refine ⟨f.restrict sdiff_subset sdiff_subset fun x ↦ ?_⟩
  simp only [mem_sdiff, mem_singleton_iff, x.2, (f x).2, true_and]
  refine not_congr ⟨fun hxc ↦ ?_, fun hfx ↦ ?_⟩
  · rw [← hfc]; exact congrArg (fun u : D ↦ (f u).1) (Subtype.ext hxc)
  · have heq : f x = f ⟨c, hcD⟩ := Subtype.ext (hfx.trans hfc.symm)
    exact congrArg Subtype.val (EquivLike.injective f heq)

/-- When $p > 0$ and $q > 0$, removing the center $c$ from $D_{p,q}$ leaves the point-generated
convex hull lattice unchanged: $\mathscr{K}^2(D \setminus \{c\}) = \mathscr{K}^2(D)$. -/
theorem chLattice_subdiamond_eq_diamond {p q : ℕ} {D : Set EuclideanPlane} {c : EuclideanPlane}
    (hp : 0 < p) (hq : 0 < q) (hD : IsDiamondConfigWithCenter p q D c) :
    chLattice (D \ {c}) = chLattice D := by
  apply le_antisymm (chLattice_mono sdiff_subset)
  have hD' := hD
  rw [isDiamondConfigWithCenter_iff] at hD
  rcases hD with ⟨_, z, s, s', hz, rfl, hs, hs', hinter, rfl⟩
  let j0 : Fin (p + q + 1) := ⟨0, by omega⟩
  let jp : Fin (p + q + 1) := ⟨p, by omega⟩
  let jN : Fin (p + q + 1) := ⟨p + q, by omega⟩
  let I := insert s (insert s' (range z)) \ {z jp}
  have hsI : s ∈ I := ⟨mem_insert _ _, fun h ↦
    hs (hz.collinear_range.subset (by rintro u (rfl | hu); exacts [h ▸ ⟨jp, rfl⟩, hu]))⟩
  have hs'I : s' ∈ I := ⟨Or.inr (mem_insert _ _), fun h ↦
    hs' (hz.collinear_range.subset (by rintro u (rfl | hu); exacts [h ▸ ⟨jp, rfl⟩, hu]))⟩
  have hz0I : z j0 ∈ I := ⟨Or.inr (Or.inr ⟨j0, rfl⟩),
    fun h ↦ absurd (Fin.mk.inj (hz.injective h)) (by omega)⟩
  have hzNI : z jN ∈ I := ⟨Or.inr (Or.inr ⟨jN, rfl⟩),
    fun h ↦ absurd (Fin.mk.inj (hz.injective h)) (by omega)⟩
  have hc_mem : singletonConvex (z jp) ∈ chLattice I := by
    have h1 := (chLattice I).sup_mem (singleton_mem_chLattice hsI) (singleton_mem_chLattice hs'I)
    have h2 := (chLattice I).sup_mem (singleton_mem_chLattice hz0I) (singleton_mem_chLattice hzNI)
    have hmeet := (chLattice I).inf_mem h1 h2
    have heq : (singletonConvex s ⊔ singletonConvex s') ⊓
        (singletonConvex (z j0) ⊔ singletonConvex (z jN)) = singletonConvex (z jp) := by
      apply SetLike.coe_injective
      rw [coe_inf_convex, coe_sup_convex, coe_sup_convex, coe_singletonConvex,
        coe_singletonConvex, coe_singletonConvex, coe_singletonConvex, coe_singletonConvex,
        Set.singleton_union, Set.singleton_union, convexHull_pair, convexHull_pair]
      exact hinter
    rwa [heq] at hmeet
  rw [chLattice_def]
  refine sInf_le ⟨bot_mem_chLattice I, fun x hx ↦ ?_⟩
  by_cases hxc : x = z jp
  · subst hxc; exact hc_mem
  · exact singleton_mem_chLattice ⟨hx, hxc⟩

/-- When $p > 0$ and $q > 0$, the completion of $I_{p,q} = D \setminus \{c\}$ is $D$. -/
theorem configCompletion_subdiamond_eq_diamond {p q : ℕ} {D : Set EuclideanPlane}
    {c : EuclideanPlane} (hp : 0 < p) (hq : 0 < q) (hD : IsDiamondConfigWithCenter p q D c) :
    configCompletion (D \ {c}) = D := by
  have hcomp : IsCompleteConfig D := (isDiamondConfig_iff.mpr ⟨c, hD⟩).isCompleteConfig
  ext x
  rw [mem_configCompletion_iff, chLattice_subdiamond_eq_diamond hp hq hD,
    ← mem_configCompletion_iff, isCompleteConfig_iff.mp hcomp]

end DiamondRealizations

/-! ### Canonical realization and automorphism group of the sporadic configuration $S_6$ -/

section SporadicRealization

private lemma sporadic_coords_of_sbtw {a b c a' b' c' : EuclideanPlane}
    (hnc : ¬ Collinear ℝ ({a', b', c'} : Set EuclideanPlane))
    (hs1 : Sbtw ℝ a a' c') (hs2 : Sbtw ℝ b b' a') (hs3 : Sbtw ℝ c c' b') :
    let Δ := perpLin (b' - a') (c' - a')
    Δ ≠ 0 ∧
      (∃ u : ℝ, 0 < u ∧ a - a' = (-u) • (c' - a')) ∧
      (∃ v : ℝ, 0 < v ∧ b - a' = (1 + v) • (b' - a')) ∧
      (∃ w : ℝ, 0 < w ∧ c - a' = (-w) • (b' - a') + (1 + w) • (c' - a')) := by
  intro Δ
  have hab' : a' ≠ b' := fun h ↦ hnc (by subst h; simpa using collinear_pair ℝ a' c')
  have hΔ : Δ ≠ 0 := mt (collinear_insert_pair_iff hab').mpr hnc
  refine ⟨hΔ, ?_, ?_, ?_⟩
  · obtain ⟨t, ⟨ht0, ht1⟩, hta⟩ := (openSegment_eq_image ℝ a c').subset
      (openSegment_eq_image_lineMap ℝ a c' ▸ Sbtw.mem_image_Ioo hs1)
    dsimp only at hta
    have h1 : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨t / (1 - t), div_pos ht0 h1, ?_⟩
    have hsub : (1 - t) • (a - a') = (-t) • (c' - a') := by
      calc (1 - t) • (a - a') = ((1 - t) • a + t • c') - a' - t • (c' - a') := by module
        _ = (-t) • (c' - a') := by rw [hta]; module
    calc a - a' = (1 - t)⁻¹ • ((1 - t) • (a - a')) := by rw [inv_smul_smul₀ h1.ne']
      _ = (-(t / (1 - t))) • (c' - a') := by
        rw [hsub, smul_smul, show (1 - t)⁻¹ * -t = -(t / (1 - t)) by ring]
  · obtain ⟨t, ⟨ht0, ht1⟩, htb⟩ := (openSegment_eq_image ℝ b a').subset
      (openSegment_eq_image_lineMap ℝ b a' ▸ Sbtw.mem_image_Ioo hs2)
    dsimp only at htb
    have h1 : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨t / (1 - t), div_pos ht0 h1, ?_⟩
    have hsub : (1 - t) • (b - a') = b' - a' := by rw [← htb]; module
    calc b - a' = (1 - t)⁻¹ • ((1 - t) • (b - a')) := by rw [inv_smul_smul₀ h1.ne']
      _ = (1 + t / (1 - t)) • (b' - a') := by
        rw [hsub, show (1 - t)⁻¹ = 1 + t / (1 - t) by field_simp [h1.ne']; ring]
  · obtain ⟨t, ⟨ht0, ht1⟩, htc⟩ := (openSegment_eq_image ℝ c b').subset
      (openSegment_eq_image_lineMap ℝ c b' ▸ Sbtw.mem_image_Ioo hs3)
    dsimp only at htc
    have h1 : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨t / (1 - t), div_pos ht0 h1, ?_⟩
    have hsub : (1 - t) • (c - a') = (-t) • (b' - a') + (c' - a') := by rw [← htc]; module
    calc c - a' = (1 - t)⁻¹ • ((1 - t) • (c - a')) := by rw [inv_smul_smul₀ h1.ne']
      _ = (-(t / (1 - t))) • (b' - a') + (1 + t / (1 - t)) • (c' - a') := by
        have hc1 : (1 - t)⁻¹ * -t = -(t / (1 - t)) := by field_simp [h1.ne']
        have hc2 : (1 - t)⁻¹ = 1 + t / (1 - t) := by field_simp [h1.ne']; ring
        rw [hsub, smul_add, smul_smul, hc1, hc2]

private lemma sporadic_outer_mem_convexHull_iff {a b c a' b' c' : EuclideanPlane}
    (hnc : ¬ Collinear ℝ ({a', b', c'} : Set EuclideanPlane))
    (hs1 : Sbtw ℝ a a' c') (hs2 : Sbtw ℝ b b' a') (hs3 : Sbtw ℝ c c' b')
    {S : Set EuclideanPlane} (hS : S ⊆ {a, b, c, a', b', c'}) :
    a ∈ convexHull ℝ S ↔ a ∈ S := by
  refine ⟨fun ha_mem ↦ by_contra fun ha_not ↦ ?_, fun haS ↦ subset_convexHull ℝ S haS⟩
  obtain ⟨hΔ, ⟨u, hu, ha_eq⟩, ⟨v, hv, hb_eq⟩, ⟨w, hw, hc_eq⟩⟩ :=
    sporadic_coords_of_sbtw hnc hs1 hs2 hs3
  let Δ := perpLin (b' - a') (c' - a')
  let ℓ : EuclideanPlane →ₗ[ℝ] ℝ :=
    (Δ⁻¹) • (-perpLin (c' - a') + perpLin (b' - a'))
  have hℓ_basis (x y : ℝ) : ℓ (x • (b' - a') + y • (c' - a')) = x + y := by
    have hanti : perpLin (c' - a') (b' - a') = -Δ := by simp [Δ, perpLin_apply]; ring
    simp only [ℓ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply,
      map_add, map_smul, perpLin_self, smul_eq_mul, hanti]
    dsimp only [Δ] at hΔ ⊢
    field_simp [hΔ]; ring
  have hℓ_neg : -ℓ a' < (-ℓ) a := by
    have hdiff : ℓ (a - a') = -u := by
      have h0 := hℓ_basis 0 (-u)
      rw [zero_smul, zero_add, ← ha_eq] at h0
      linarith
    simp only [LinearMap.neg_apply]
    rw [map_sub] at hdiff; linarith
  refine notMem_convexHull_of_linear_lt (-ℓ) (c := -ℓ a') (fun q hq ↦ ?_) hℓ_neg ha_mem
  simp only [LinearMap.neg_apply, neg_le_neg_iff]
  have hq_ge : 0 ≤ ℓ (q - a') := by
    rcases hS hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hq ha_not
    · have := hℓ_basis (1 + v) 0; rw [zero_smul, add_zero, ← hb_eq] at this; linarith
    · have := hℓ_basis (-w) (1 + w); rw [← hc_eq] at this; linarith
    · simp
    · have := hℓ_basis 1 0; simp only [one_smul, zero_smul, add_zero] at this; linarith
    · have := hℓ_basis 0 1; simp only [zero_smul, one_smul, zero_add] at this; linarith
  rw [map_sub] at hq_ge; linarith

private lemma sporadic_inner_mem_convexHull_iff {a b c a' b' c' : EuclideanPlane}
    (hnc : ¬ Collinear ℝ ({a', b', c'} : Set EuclideanPlane))
    (hs1 : Sbtw ℝ a a' c') (hs2 : Sbtw ℝ b b' a') (hs3 : Sbtw ℝ c c' b')
    {S : Set EuclideanPlane} (hS : S ⊆ {a, b, c, a', b', c'}) :
    a' ∈ convexHull ℝ S ↔
      a' ∈ S ∨ (a ∈ S ∧ c' ∈ S) ∨ (a ∈ S ∧ c ∈ S ∧ b' ∈ S) ∨ (a ∈ S ∧ b ∈ S ∧ c ∈ S) := by
  obtain ⟨hΔ, ⟨u, hu, ha_eq⟩, ⟨v, hv, hb_eq⟩, ⟨w, hw, hc_eq⟩⟩ :=
    sporadic_coords_of_sbtw hnc hs1 hs2 hs3
  let Δ := perpLin (b' - a') (c' - a')
  let ξ : EuclideanPlane →ₗ[ℝ] ℝ := (Δ⁻¹) • (-perpLin (c' - a'))
  let η : EuclideanPlane →ₗ[ℝ] ℝ := (Δ⁻¹) • perpLin (b' - a')
  have hξη (x y : ℝ) :
      ξ (x • (b' - a') + y • (c' - a')) = x ∧ η (x • (b' - a') + y • (c' - a')) = y := by
    have hanti : perpLin (c' - a') (b' - a') = -Δ := by simp [Δ, perpLin_apply]; ring
    refine ⟨?_, ?_⟩
    · simp only [ξ, LinearMap.smul_apply, LinearMap.neg_apply, map_add, map_smul,
        perpLin_self, smul_eq_mul, hanti]
      dsimp only [Δ] at hΔ ⊢
      field_simp [hΔ]; ring
    · simp only [η, LinearMap.smul_apply, map_add, map_smul, perpLin_self, smul_eq_mul]
      dsimp only [Δ] at hΔ ⊢
      field_simp [hΔ]; ring
  constructor
  · intro ha'_mem
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hna', hnac', hnacb', hnabc⟩
    by_cases haS : a ∈ S
    · have hnc'S : c' ∉ S := hnac' haS
      by_cases hcS : c ∈ S
      · have hnb'S : b' ∉ S := hnacb' haS hcS
        have hnbS : b ∉ S := fun hbS ↦ hnabc haS hbS hcS
        let ℓ : EuclideanPlane →ₗ[ℝ] ℝ := (1 + u + w) • ξ + w • η
        refine notMem_convexHull_of_linear_lt ℓ (c := ℓ a' - u * w) (fun q hq ↦ ?_)
          (by linarith [mul_pos hu hw]) ha'_mem
        have hval : ℓ (q - a') ≤ -u * w := by
          rcases hS hq with rfl | rfl | rfl | rfl | rfl | rfl
          · have h := hξη 0 (-u)
            rw [zero_smul, zero_add, ← ha_eq] at h
            simp only [ℓ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.1, h.2]
            linarith
          · exact absurd hq hnbS
          · have h := hξη (-w) (1 + w)
            rw [← hc_eq] at h
            simp only [ℓ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.1, h.2]
            linarith
          · exact absurd hq hna'
          · exact absurd hq hnb'S
          · exact absurd hq hnc'S
        rw [map_sub] at hval; linarith
      · let ℓ : EuclideanPlane →ₗ[ℝ] ℝ := η - u • ξ
        refine notMem_convexHull_of_linear_lt ℓ (c := ℓ a' - u) (fun q hq ↦ ?_)
          (by linarith) ha'_mem
        have hval : ℓ (q - a') ≤ -u := by
          rcases hS hq with rfl | rfl | rfl | rfl | rfl | rfl
          · have h := hξη 0 (-u)
            rw [zero_smul, zero_add, ← ha_eq] at h
            simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h.1, h.2]
            linarith
          · have h := hξη (1 + v) 0
            rw [zero_smul, add_zero, ← hb_eq] at h
            simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h.1, h.2]
            nlinarith
          · exact absurd hq hcS
          · exact absurd hq hna'
          · have h := hξη 1 0
            simp only [one_smul, zero_smul, add_zero] at h
            simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h.1, h.2]
            linarith
          · exact absurd hq hnc'S
        rw [map_sub] at hval; linarith
    · let ℓ : EuclideanPlane →ₗ[ℝ] ℝ := -(ξ + η)
      refine notMem_convexHull_of_linear_lt ℓ (c := ℓ a' - 1) (fun q hq ↦ ?_)
        (by linarith) ha'_mem
      have hval : 1 ≤ (ξ + η) (q - a') := by
        rcases hS hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hq haS
        · have h := hξη (1 + v) 0; rw [zero_smul, add_zero, ← hb_eq] at h
          simp only [LinearMap.add_apply, h.1, h.2]; linarith
        · have h := hξη (-w) (1 + w); rw [← hc_eq] at h
          simp only [LinearMap.add_apply, h.1, h.2]; linarith
        · exact absurd hq hna'
        · have h := hξη 1 0; simp only [one_smul, zero_smul, add_zero] at h
          simp only [LinearMap.add_apply, h.1, h.2]; linarith
        · have h := hξη 0 1; simp only [zero_smul, one_smul, zero_add] at h
          simp only [LinearMap.add_apply, h.1, h.2]; linarith
      simp only [ℓ, LinearMap.neg_apply]
      rw [map_sub] at hval; linarith
  · rintro (ha'S | ⟨haS, hc'S⟩ | ⟨haS, hcS, hb'S⟩ | ⟨haS, hbS, hcS⟩)
    · exact subset_convexHull ℝ S ha'S
    · exact (convex_convexHull ℝ S).segment_subset
        (subset_convexHull ℝ S haS) (subset_convexHull ℝ S hc'S) hs1.wbtw.mem_segment
    · have hc'_hull : c' ∈ convexHull ℝ S :=
        (convex_convexHull ℝ S).segment_subset
          (subset_convexHull ℝ S hcS) (subset_convexHull ℝ S hb'S) hs3.wbtw.mem_segment
      exact (convex_convexHull ℝ S).segment_subset
        (subset_convexHull ℝ S haS) hc'_hull hs1.wbtw.mem_segment
    · let D : ℝ := (1 + u) * (1 + v) * (1 + w) - u * v * w
      have hD_pos : 0 < D := by
        have : D = 1 + u + v + w + u * v + v * w + w * u := by dsimp [D]; ring
        rw [this]; positivity
      let wA := (1 + v) * (1 + w) / D
      let wB := u * w / D
      let wC := u * (1 + v) / D
      have hwsum : wA + wB + wC = 1 := by
        dsimp only [wA, wB, wC]
        field_simp [hD_pos.ne']
        dsimp only [D]
        ring
      have hcomb : wA • a + wB • b + wC • c = a' := by
        have hzero : wA • (a - a') + wB • (b - a') + wC • (c - a') = 0 := by
          rw [ha_eq, hb_eq, hc_eq]
          have h1 : wB * (1 + v) + wC * (-w) = 0 := by
            dsimp only [wB, wC]; field_simp [hD_pos.ne']; ring
          have h2 : wA * (-u) + wC * (1 + w) = 0 := by
            dsimp only [wA, wC]; field_simp [hD_pos.ne']; ring
          calc wA • (-u) • (c' - a') + wB • (1 + v) • (b' - a') +
                wC • ((-w) • (b' - a') + (1 + w) • (c' - a'))
              = (wB * (1 + v) + wC * (-w)) • (b' - a') +
                (wA * (-u) + wC * (1 + w)) • (c' - a') := by module
            _ = 0 := by rw [h1, h2, zero_smul, zero_smul, add_zero]
        calc wA • a + wB • b + wC • c
            = (wA • (a - a') + wB • (b - a') + wC • (c - a')) + (wA + wB + wC) • a' := by module
          _ = a' := by rw [hzero, hwsum, zero_add, one_smul]
      exact mem_convexHull_of_exists_fintype ![wA, wB, wC] ![a, b, c]
        (fun i ↦ by fin_cases i <;> dsimp [wA, wB, wC] <;> positivity)
        (by simpa [Fin.sum_univ_three, add_assoc] using hwsum)
        (fun i ↦ by fin_cases i <;> assumption)
        (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)

private lemma vec6_injective {α : Type*} {x₀ x₁ x₂ x₃ x₄ x₅ : α}
    (hnod : ([x₀, x₁, x₂, x₃, x₄, x₅]).Nodup) :
    Function.Injective (![x₀, x₁, x₂, x₃, x₄, x₅] : Fin 6 → α) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnod
  rcases hnod with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by assumption) |
    exact absurd hij.symm (by assumption)

private lemma sporadic_inner_not_collinear {a b c a' b' c' : EuclideanPlane}
    (hnod : ([a, b, c, a', b', c']).Nodup)
    (hcol : ∀ T ⊆ ({a, b, c, a', b', c'} : Set EuclideanPlane), 3 ≤ T.encard → Collinear ℝ T →
      T = {a, a', c'} ∨ T = {b, b', a'} ∨ T = {c, c', b'}) :
    ¬ Collinear ℝ ({a', b', c'} : Set EuclideanPlane) := fun hc ↦ by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnod
  rcases hnod with ⟨⟨_, _, _, hab', _⟩, ⟨_, _, _, hbc'⟩, ⟨hca', _, _⟩, ⟨ha'b', ha'c'⟩, hb'c', _⟩
  have hcard : ({a', b', c'} : Set EuclideanPlane).encard = 3 := by
    have hn : ({a', b', c'} : Set EuclideanPlane).ncard = 3 := by
      rw [ncard_insert_of_notMem (by simp [ha'b', ha'c']), ncard_pair hb'c']
    rw [(Set.toFinite _).encard_eq_coe_toFinset_card,
      ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hn]; rfl
  rcases hcol {a', b', c'} (by intro z; simp; tauto) (by rw [hcard]) hc with h | h | h
  · have hm : b' ∈ ({a, a', c'} : Set EuclideanPlane) := h ▸ Or.inr (Or.inl rfl)
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with h1 | h1 | h1
    exacts [hab' h1.symm, ha'b' h1.symm, hb'c' h1]
  · have hm : c' ∈ ({b, b', a'} : Set EuclideanPlane) := h ▸ Or.inr (Or.inr rfl)
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with h1 | h1 | h1
    exacts [hbc' h1.symm, hb'c' h1.symm, ha'c' h1.symm]
  · have hm : a' ∈ ({c, c', b'} : Set EuclideanPlane) := h ▸ Or.inl rfl
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with h1 | h1 | h1
    exacts [hca' h1.symm, ha'c' h1, ha'b' h1]

/-- Every sporadic six-point configuration $S_6$ is equivalent to `stdSporadic`. -/
theorem IsSporadicConfig.configEquiv_stdSporadic {X : Set EuclideanPlane}
    (hX : IsSporadicConfig X) : ConfigEquiv X stdSporadic := by
  have hY := isSporadicConfig_stdSporadic
  rw [isSporadicConfig_iff] at hX hY
  rcases hX with ⟨a₁, b₁, c₁, a₁', b₁', c₁', hnod₁, rfl, hs1₁, hs2₁, hs3₁, hcol₁⟩
  rcases hY with ⟨a₂, b₂, c₂, a₂', b₂', c₂', hnod₂, hY_eq, hs1₂, hs2₂, hs3₂, hcol₂⟩
  have hnc₁ := sporadic_inner_not_collinear hnod₁ hcol₁
  have hnc₂ := sporadic_inner_not_collinear hnod₂ fun T hT ↦ hcol₂ T (hY_eq ▸ hT)
  let v₁ : Fin 6 → EuclideanPlane := ![a₁, b₁, c₁, a₁', b₁', c₁']
  let v₂ : Fin 6 → EuclideanPlane := ![a₂, b₂, c₂, a₂', b₂', c₂']
  have hrg (a b c a' b' c' : EuclideanPlane) :
      range (![a, b, c, a', b', c'] : Fin 6 → EuclideanPlane) = {a, b, c, a', b', c'} := by
    ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      by rintro (rfl | rfl | rfl | rfl | rfl | rfl);
         exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]⟩
  let e₁ : Fin 6 ≃ ({a₁, b₁, c₁, a₁', b₁', c₁'} : Set EuclideanPlane) :=
    Equiv.ofBijective (fun i ↦ ⟨v₁ i, by rw [← hrg]; exact mem_range_self i⟩)
      ⟨fun i j hij ↦ vec6_injective hnod₁ (congrArg Subtype.val hij),
       fun ⟨z, hz⟩ ↦ by obtain ⟨i, rfl⟩ := (hrg a₁ b₁ c₁ a₁' b₁' c₁').symm ▸ hz; exact ⟨i, rfl⟩⟩
  let e₂ : Fin 6 ≃ stdSporadic :=
    Equiv.ofBijective (fun i ↦ ⟨v₂ i, by rw [hY_eq, ← hrg]; exact mem_range_self i⟩)
      ⟨fun i j hij ↦ vec6_injective hnod₂ (congrArg Subtype.val hij),
       fun ⟨z, hz⟩ ↦ by
         obtain ⟨i, rfl⟩ := ((hrg a₂ b₂ c₂ a₂' b₂' c₂').trans hY_eq.symm).symm ▸ hz
         exact ⟨i, rfl⟩⟩
  have he₁_val (j : Fin 6) : (e₁ j).1 = v₁ j := rfl
  have he₂_val (j : Fin 6) : (e₂ j).1 = v₂ j := rfl
  rw [configEquiv_def]
  refine ⟨configIsoOfEquiv e₁ e₂ fun A k ↦ ?_⟩
  have hmem (j : Fin 6) :
      v₂ j ∈ Subtype.val '' ((e₁.symm.trans e₂) '' A) ↔ v₁ j ∈ Subtype.val '' A :=
    mem_val_image_equiv e₁ e₂ j A
  have hS₁ : Subtype.val '' A ⊆ {a₁, b₁, c₁, a₁', b₁', c₁'} := Subtype.coe_image_subset _ _
  have hS₂ : Subtype.val '' ((e₁.symm.trans e₂) '' A) ⊆ {a₂, b₂, c₂, a₂', b₂', c₂'} :=
    hY_eq ▸ Subtype.coe_image_subset _ _
  have hnc₁_b : ¬ Collinear ℝ ({b₁', c₁', a₁'} : Set EuclideanPlane) :=
    fun h ↦ hnc₁ (h.subset (by intro z; simp; tauto))
  have hnc₁_c : ¬ Collinear ℝ ({c₁', a₁', b₁'} : Set EuclideanPlane) :=
    fun h ↦ hnc₁ (h.subset (by intro z; simp; tauto))
  have hnc₂_b : ¬ Collinear ℝ ({b₂', c₂', a₂'} : Set EuclideanPlane) :=
    fun h ↦ hnc₂ (h.subset (by intro z; simp; tauto))
  have hnc₂_c : ¬ Collinear ℝ ({c₂', a₂', b₂'} : Set EuclideanPlane) :=
    fun h ↦ hnc₂ (h.subset (by intro z; simp; tauto))
  have hS₁_b : Subtype.val '' A ⊆ {b₁, c₁, a₁, b₁', c₁', a₁'} :=
    fun z hz ↦ by rcases hS₁ hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hS₁_c : Subtype.val '' A ⊆ {c₁, a₁, b₁, c₁', a₁', b₁'} :=
    fun z hz ↦ by rcases hS₁ hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hS₂_b : Subtype.val '' ((e₁.symm.trans e₂) '' A) ⊆ {b₂, c₂, a₂, b₂', c₂', a₂'} :=
    fun z hz ↦ by rcases hS₂ hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hS₂_c : Subtype.val '' ((e₁.symm.trans e₂) '' A) ⊆ {c₂, a₂, b₂, c₂', a₂', b₂'} :=
    fun z hz ↦ by rcases hS₂ hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [mem_rchOperator_iff, mem_rchOperator_iff, he₁_val k, he₂_val k]
  have h0 : a₂ ∈ Subtype.val '' ((e₁.symm.trans e₂) '' A) ↔ a₁ ∈ Subtype.val '' A := hmem 0
  have h1 : b₂ ∈ Subtype.val '' ((e₁.symm.trans e₂) '' A) ↔ b₁ ∈ Subtype.val '' A := hmem 1
  have h2 : c₂ ∈ Subtype.val '' ((e₁.symm.trans e₂) '' A) ↔ c₁ ∈ Subtype.val '' A := hmem 2
  have h3 : a₂' ∈ Subtype.val '' ((e₁.symm.trans e₂) '' A) ↔ a₁' ∈ Subtype.val '' A := hmem 3
  have h4 : b₂' ∈ Subtype.val '' ((e₁.symm.trans e₂) '' A) ↔ b₁' ∈ Subtype.val '' A := hmem 4
  have h5 : c₂' ∈ Subtype.val '' ((e₁.symm.trans e₂) '' A) ↔ c₁' ∈ Subtype.val '' A := hmem 5
  fin_cases k
  · change a₁ ∈ _ ↔ a₂ ∈ _
    rw [sporadic_outer_mem_convexHull_iff hnc₁ hs1₁ hs2₁ hs3₁ hS₁,
      sporadic_outer_mem_convexHull_iff hnc₂ hs1₂ hs2₂ hs3₂ hS₂, h0]
  · change b₁ ∈ _ ↔ b₂ ∈ _
    rw [sporadic_outer_mem_convexHull_iff hnc₁_b hs2₁ hs3₁ hs1₁ hS₁_b,
      sporadic_outer_mem_convexHull_iff hnc₂_b hs2₂ hs3₂ hs1₂ hS₂_b, h1]
  · change c₁ ∈ _ ↔ c₂ ∈ _
    rw [sporadic_outer_mem_convexHull_iff hnc₁_c hs3₁ hs1₁ hs2₁ hS₁_c,
      sporadic_outer_mem_convexHull_iff hnc₂_c hs3₂ hs1₂ hs2₂ hS₂_c, h2]
  · change a₁' ∈ _ ↔ a₂' ∈ _
    rw [sporadic_inner_mem_convexHull_iff hnc₁ hs1₁ hs2₁ hs3₁ hS₁,
      sporadic_inner_mem_convexHull_iff hnc₂ hs1₂ hs2₂ hs3₂ hS₂, h0, h1, h2, h3, h4, h5]
  · change b₁' ∈ _ ↔ b₂' ∈ _
    rw [sporadic_inner_mem_convexHull_iff hnc₁_b hs2₁ hs3₁ hs1₁ hS₁_b,
      sporadic_inner_mem_convexHull_iff hnc₂_b hs2₂ hs3₂ hs1₂ hS₂_b, h0, h1, h2, h3, h4, h5]
  · change c₁' ∈ _ ↔ c₂' ∈ _
    rw [sporadic_inner_mem_convexHull_iff hnc₁_c hs3₁ hs1₁ hs2₁ hS₁_c,
      sporadic_inner_mem_convexHull_iff hnc₂_c hs3₂ hs1₂ hs2₂ hS₂_c, h0, h1, h2, h3, h4, h5]

private lemma mem_stdSporadic_cases {q : EuclideanPlane} (hq : q ∈ stdSporadic) :
    q = planePt 0 0 ∨ q = planePt 7 0 ∨ q = planePt 0 7 ∨
      q = planePt 1 2 ∨ q = planePt 4 1 ∨ q = planePt 2 4 := by
  rwa [stdSporadic_def] at hq

private noncomputable def sporadicRotAffine : EuclideanPlane ≃ᵃ[ℝ] EuclideanPlane :=
  let L : EuclideanPlane ≃ₗ[ℝ] EuclideanPlane :=
    { toFun := fun p ↦ planePt (-p 0 - p 1) (p 0)
      map_add' := fun p q ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp; ring
      map_smul' := fun r p ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp; ring
      invFun := fun q ↦ planePt (q 1) (-q 0 - q 1)
      left_inv := fun p ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp
      right_inv := fun q ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp; ring }
  L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (planePt 7 0))

private lemma sporadicRotAffine_image : sporadicRotAffine '' stdSporadic = stdSporadic := by
  rw [stdSporadic_def]
  ext p
  simp only [mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inl (PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]))
    · exact Or.inr (Or.inr (Or.inl
        (PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine])))
    · exact Or.inl (PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine])
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]; norm_num)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]; norm_num)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]; norm_num))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨planePt 0 7, by simp, PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]⟩
    · exact ⟨planePt 0 0, by simp, PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]⟩
    · exact ⟨planePt 7 0, by simp, PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]⟩
    · exact ⟨planePt 2 4, by simp,
        PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]; norm_num⟩
    · exact ⟨planePt 1 2, by simp,
        PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]; norm_num⟩
    · exact ⟨planePt 4 1, by simp,
        PiLp.ext fun k ↦ by fin_cases k <;> simp [sporadicRotAffine]; norm_num⟩

private def sporadicIdxZ : Fin 6 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (7, 0) | 2 => (0, 7)
  | 3 => (1, 2) | 4 => (4, 1) | 5 => (2, 4)

private lemma sporadicIdxZ_col_triples :
    ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k →
      ((sporadicIdxZ k).1 - (sporadicIdxZ i).1) * ((sporadicIdxZ j).2 - (sporadicIdxZ i).2) -
        ((sporadicIdxZ k).2 - (sporadicIdxZ i).2) * ((sporadicIdxZ j).1 - (sporadicIdxZ i).1) = 0 →
      ({i, j, k} : Finset (Fin 6)) = {0, 3, 5} ∨
      ({i, j, k} : Finset (Fin 6)) = {1, 4, 3} ∨
      ({i, j, k} : Finset (Fin 6)) = {2, 5, 4} := by decide

private lemma configAut_stdSporadic_eq_one_of_fix_zero (f : ConfigAut stdSporadic)
    (hf0 : (f ⟨planePt 0 0, by rw [stdSporadic_def]; simp⟩).1 = planePt 0 0) :
    f = 1 := by
  have hmem (x y : ℝ) (h : planePt x y ∈ ({planePt 0 0, planePt 7 0, planePt 0 7,
      planePt 1 2, planePt 4 1, planePt 2 4} : Set EuclideanPlane)) :
      planePt x y ∈ stdSporadic := stdSporadic_def ▸ h
  let p0 : stdSporadic := ⟨planePt 0 0, hmem 0 0 (by simp)⟩
  let p1 : stdSporadic := ⟨planePt 7 0, hmem 7 0 (by simp)⟩
  let p2 : stdSporadic := ⟨planePt 0 7, hmem 0 7 (by simp)⟩
  let q0 : stdSporadic := ⟨planePt 1 2, hmem 1 2 (by simp)⟩
  let q1 : stdSporadic := ⟨planePt 4 1, hmem 4 1 (by simp)⟩
  let q2 : stdSporadic := ⟨planePt 2 4, hmem 2 4 (by simp)⟩
  have hmid {u v w : EuclideanPlane} (hne : u ≠ w)
      (h : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w = v) : Sbtw ℝ u v w :=
    sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      rw [AffineMap.lineMap_apply_module, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]; exact h⟩,
      hne⟩
  have hs0 : Sbtw ℝ p0.1 q0.1 q2.1 :=
    hmid (by simp [p0, q2, planePt_ext_iff])
      (PiLp.ext fun k ↦ by fin_cases k <;> simp [p0, q0, q2]; norm_num)
  have hs1 : Sbtw ℝ p1.1 q1.1 q0.1 :=
    hmid (by simp [p1, q0, planePt_ext_iff])
      (PiLp.ext fun k ↦ by fin_cases k <;> simp [p1, q1, q0]; norm_num)
  have hcases_sp (z : stdSporadic) :
      z = p0 ∨ z = p1 ∨ z = p2 ∨ z = q0 ∨ z = q1 ∨ z = q2 := by
    rcases mem_stdSporadic_cases z.2 with h | h | h | h | h | h
    exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)),
      Or.inr (Or.inr (Or.inl (Subtype.ext h))),
      Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h)))))]
  let pt6 : Fin 6 → EuclideanPlane := fun i ↦
    planePt ((sporadicIdxZ i).1 : ℝ) ((sporadicIdxZ i).2 : ℝ)
  have hex_idx (z : stdSporadic) : ∃ i : Fin 6, z.1 = pt6 i := by
    rcases mem_stdSporadic_cases z.2 with h | h | h | h | h | h
    exacts [⟨0, by simpa [pt6, sporadicIdxZ] using h⟩, ⟨1, by simpa [pt6, sporadicIdxZ] using h⟩,
      ⟨2, by simpa [pt6, sporadicIdxZ] using h⟩, ⟨3, by simpa [pt6, sporadicIdxZ] using h⟩,
      ⟨4, by simpa [pt6, sporadicIdxZ] using h⟩, ⟨5, by simpa [pt6, sporadicIdxZ] using h⟩]
  have hcol_only : ∀ u v w : stdSporadic, Sbtw ℝ u.1 v.1 w.1 →
      ({u.1, v.1, w.1} : Set EuclideanPlane) = {planePt 0 0, planePt 1 2, planePt 2 4} ∨
      ({u.1, v.1, w.1} : Set EuclideanPlane) = {planePt 7 0, planePt 4 1, planePt 1 2} ∨
      ({u.1, v.1, w.1} : Set EuclideanPlane) = {planePt 0 7, planePt 2 4, planePt 4 1} := by
    intro u v w hsb
    obtain ⟨i, hi⟩ := hex_idx u; obtain ⟨j, hj⟩ := hex_idx v; obtain ⟨k, hk⟩ := hex_idx w
    have hij : i ≠ j := fun e ↦ hsb.left_ne (hi.trans ((e ▸ rfl : pt6 i = pt6 j).trans hj.symm))
    have hjk : j ≠ k := fun e ↦ hsb.ne_right (hj.trans ((e ▸ rfl : pt6 j = pt6 k).trans hk.symm))
    have hik : i ≠ k :=
      fun e ↦ hsb.left_ne_right (hi.trans ((e ▸ rfl : pt6 i = pt6 k).trans hk.symm))
    have hperp := (collinear_insert_pair_iff (x := v.1) hsb.left_ne_right).mp
      (hsb.wbtw.collinear.subset (by rintro x (rfl | rfl | rfl) <;> simp))
    have hdetZ :
        ((sporadicIdxZ k).1 - (sporadicIdxZ i).1) * ((sporadicIdxZ j).2 - (sporadicIdxZ i).2) -
          ((sporadicIdxZ k).2 - (sporadicIdxZ i).2) * ((sporadicIdxZ j).1 - (sporadicIdxZ i).1) =
          0 := by
      apply Int.cast_injective (α := ℝ); push_cast
      simpa [hi, hj, hk, pt6, perpLin_apply] using hperp
    have himg : ({u.1, v.1, w.1} : Set EuclideanPlane) =
        pt6 '' (({i, j, k} : Finset (Fin 6)) : Set (Fin 6)) := by
      simp [hi, hj, hk, image_insert_eq]
    rcases sporadicIdxZ_col_triples i j k hij hjk hik hdetZ with hset | hset | hset <;>
      rw [himg, hset]
    · left; simp [pt6, sporadicIdxZ, image_insert_eq]
    · right; left; simp [pt6, sporadicIdxZ, image_insert_eq]
    · right; right; simp [pt6, sporadicIdxZ, image_insert_eq]
  have hfs0 : Sbtw ℝ (f p0).1 (f q0).1 (f q2).1 := f.sbtw_iff.mpr hs0
  have hfq02 : (f q0).1 = planePt 1 2 ∧ (f q2).1 = planePt 2 4 := by
    have hset := hcol_only (f p0) (f q0) (f q2) hfs0
    rw [hf0] at hset hfs0
    rcases hset with h | h | h
    · have hmem_q0 : (f q0).1 ∈ ({planePt 0 0, planePt 1 2, planePt 2 4} : Set EuclideanPlane) :=
        h ▸ Or.inr (Or.inl rfl)
      have hmem_q2 : (f q2).1 ∈ ({planePt 0 0, planePt 1 2, planePt 2 4} : Set EuclideanPlane) :=
        h ▸ Or.inr (Or.inr rfl)
      simp only [mem_insert_iff, mem_singleton_iff] at hmem_q0 hmem_q2
      rcases hmem_q0 with h1 | h1 | h1
      · exact absurd h1.symm hfs0.left_ne
      · rcases hmem_q2 with h2 | h2 | h2
        · exact absurd h2.symm hfs0.left_ne_right
        · exact absurd (h1.trans h2.symm) hfs0.ne_right
        · exact ⟨h1, h2⟩
      · rcases hmem_q2 with h2 | h2 | h2
        · exact absurd h2.symm hfs0.left_ne_right
        · exfalso
          rw [h1, h2] at hfs0
          obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := Sbtw.mem_image_Ioo hfs0
          have h0 := congrArg (fun u : EuclideanPlane ↦ u 0) ht
          simp [AffineMap.lineMap_apply_module] at h0; linarith
        · exact absurd (h1.trans h2.symm) hfs0.ne_right
    · have : planePt 0 0 ∈ ({planePt 7 0, planePt 4 1, planePt 1 2} : Set EuclideanPlane) :=
        h ▸ Or.inl rfl
      simp [planePt_ext_iff] at this
    · have : planePt 0 0 ∈ ({planePt 0 7, planePt 2 4, planePt 4 1} : Set EuclideanPlane) :=
        h ▸ Or.inl rfl
      simp [planePt_ext_iff] at this
  have hfs1 : Sbtw ℝ (f p1).1 (f q1).1 (f q0).1 := f.sbtw_iff.mpr hs1
  have hfq1 : (f p1).1 = planePt 7 0 ∧ (f q1).1 = planePt 4 1 := by
    have hset := hcol_only (f p1) (f q1) (f q0) hfs1
    rw [hfq02.1] at hset hfs1
    rcases hset with h | h | h
    · exfalso
      have hm24 : planePt 2 4 ∈ ({(f p1).1, (f q1).1, planePt 1 2} : Set EuclideanPlane) :=
        h.symm ▸ Or.inr (Or.inr rfl)
      simp only [mem_insert_iff, mem_singleton_iff] at hm24
      rcases hm24 with hz | hz | hz
      · have heq := EquivLike.injective f (Subtype.ext (hz.symm.trans hfq02.2.symm))
        have := congrArg (fun u : stdSporadic ↦ u.1 0) heq; simp [p1, q2] at this
      · have heq := EquivLike.injective f (Subtype.ext (hz.symm.trans hfq02.2.symm))
        have := congrArg (fun u : stdSporadic ↦ u.1 0) heq; simp [q1, q2] at this
      · simp [planePt_ext_iff] at hz
    · have hm1 : (f p1).1 ∈ ({planePt 7 0, planePt 4 1, planePt 1 2} : Set EuclideanPlane) :=
        h ▸ Or.inl rfl
      have hm2 : (f q1).1 ∈ ({planePt 7 0, planePt 4 1, planePt 1 2} : Set EuclideanPlane) :=
        h ▸ Or.inr (Or.inl rfl)
      simp only [mem_insert_iff, mem_singleton_iff] at hm1 hm2
      rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
      all_goals
        try exact absurd (h1.trans h2.symm) hfs1.left_ne
        try exact absurd h1 hfs1.left_ne_right
        try exact absurd h2 hfs1.ne_right
      · exact ⟨h1, h2⟩
      · exfalso
        rw [h1, h2] at hfs1
        obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := Sbtw.mem_image_Ioo hfs1
        have h0 := congrArg (fun u : EuclideanPlane ↦ u 0) ht
        simp [AffineMap.lineMap_apply_module] at h0; linarith
    · have : planePt 1 2 ∈ ({planePt 0 7, planePt 2 4, planePt 4 1} : Set EuclideanPlane) :=
        h ▸ Or.inr (Or.inr rfl)
      simp [planePt_ext_iff] at this
  have hfp2 : f p2 = p2 := by
    rcases hcases_sp (f p2) with h | h | h | h | h | h
    · exact absurd (EquivLike.injective f (h.trans (Subtype.ext hf0).symm))
        (by simp [p2, planePt_ext_iff])
    · exact absurd (EquivLike.injective f (h.trans (Subtype.ext hfq1.1).symm))
        (by simp [p2, p1, planePt_ext_iff])
    · exact h
    · exact absurd (EquivLike.injective f (h.trans (Subtype.ext hfq02.1).symm))
        (by simp [p2, q0, planePt_ext_iff])
    · exact absurd (EquivLike.injective f (h.trans (Subtype.ext hfq1.2).symm))
        (by simp [p2, q1, planePt_ext_iff])
    · exact absurd (EquivLike.injective f (h.trans (Subtype.ext hfq02.2).symm))
        (by simp [p2, q2, planePt_ext_iff])
  apply ConfigIso.ext; rintro ⟨x, hx⟩; apply Subtype.ext
  simp only [configAut_one_apply]
  rcases mem_stdSporadic_cases hx with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hf0, hfq1.1, congrArg Subtype.val hfp2, hfq02.1, hfq1.2, hfq02.2]

/-- The automorphism group of `stdSporadic` is isomorphic to $\mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def stdSporadic_aut_equiv : ConfigAut stdSporadic ≃* Multiplicative (ZMod 3) := by
  let rot : ConfigAut stdSporadic := affineEquivConfigIso sporadicRotAffine sporadicRotAffine_image
  have hrot3 : rot ^ 3 = 1 := by
    apply ConfigIso.ext; intro x; apply Subtype.ext
    simp only [pow_succ, pow_zero, one_mul, configAut_mul_apply, configAut_one_apply, rot,
      affineEquivConfigIso_apply]
    apply PiLp.ext; intro k; fin_cases k <;> simp [sporadicRotAffine] <;> ring
  let ψ : Multiplicative (ZMod 3) →* ConfigAut stdSporadic :=
    { toFun := fun k ↦ rot ^ (ZMod.val (Multiplicative.toAdd k))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul]
        have hmod : (ZMod.val (Multiplicative.toAdd a + Multiplicative.toAdd b)) % 3 =
            (ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)) % 3 := by
          rw [ZMod.val_add, Nat.mod_mod]
        have hpow_mod (m : ℕ) : rot ^ m = rot ^ (m % 3) := by
          conv_lhs => rw [← Nat.div_add_mod m 3]
          rw [pow_add, pow_mul, hrot3, one_pow, one_mul]
        rw [hpow_mod, hmod, ← hpow_mod, pow_add] }
  let p0 : stdSporadic := ⟨planePt 0 0, by rw [stdSporadic_def]; simp⟩
  have hψ0 : (ψ (Multiplicative.ofAdd 0) p0).1 = planePt 0 0 := by
    have hv0 : ZMod.val (0 : ZMod 3) = 0 := rfl
    simp [ψ, hv0, p0]
  have hψ1 : (ψ (Multiplicative.ofAdd 1) p0).1 = planePt 7 0 := by
    have hv1 : ZMod.val (1 : ZMod 3) = 1 := rfl
    simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hv1, pow_one, rot,
      affineEquivConfigIso_apply]
    exact PiLp.ext fun k ↦ by fin_cases k <;> simp [p0, sporadicRotAffine]
  have hψ2 : (ψ (Multiplicative.ofAdd 2) p0).1 = planePt 0 7 := by
    have hv2 : ZMod.val (2 : ZMod 3) = 2 := rfl
    simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hv2, pow_succ, pow_zero, one_mul,
      configAut_mul_apply, rot, affineEquivConfigIso_apply]
    exact PiLp.ext fun k ↦ by fin_cases k <;> simp [p0, sporadicRotAffine]
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have hp := congrArg (fun g : ConfigAut stdSporadic ↦ (g p0).1) hab
    rcases a with a; rcases b with b
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (hψ0.symm.trans (hp.trans hψ1)) (by simp [planePt_ext_iff])
    · exact absurd (hψ0.symm.trans (hp.trans hψ2)) (by simp [planePt_ext_iff])
    · exact absurd (hψ1.symm.trans (hp.trans hψ0)) (by simp [planePt_ext_iff])
    · rfl
    · exact absurd (hψ1.symm.trans (hp.trans hψ2)) (by simp [planePt_ext_iff])
    · exact absurd (hψ2.symm.trans (hp.trans hψ0)) (by simp [planePt_ext_iff])
    · exact absurd (hψ2.symm.trans (hp.trans hψ1)) (by simp [planePt_ext_iff])
    · rfl
  have hψ_surj : Function.Surjective ψ := by
    intro f
    have hrel : (f p0).1 ∈ relExtremePoints stdSporadic := by
      have himg := f.image_relExtremePoints
      rw [← himg]
      refine ⟨f p0, ⟨p0, ?_, rfl⟩, rfl⟩
      rw [mem_preimage, mem_relExtremePoints_iff, isRelConvex_iff, rch_def]
      refine ⟨p0.2, Subset.antisymm (fun z ⟨hz, hzS⟩ ↦ ⟨hzS, fun h0 ↦ ?_⟩)
        fun _ hy ↦ ⟨subset_convexHull ℝ _ hy, hy.1⟩⟩
      subst h0
      have hnc : ¬ Collinear ℝ ({planePt 1 2, planePt 4 1, planePt 2 4} : Set EuclideanPlane) :=
        not_collinear_of_det_ne_zero (by simp; norm_num)
      have hmid {u v w : EuclideanPlane} (hne : u ≠ w)
          (h : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w = v) : Sbtw ℝ u v w :=
        sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
          rw [AffineMap.lineMap_apply_module, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
          exact h⟩, hne⟩
      have hs_a : Sbtw ℝ (planePt 0 0) (planePt 1 2) (planePt 2 4) :=
        hmid (by simp [planePt_ext_iff]) (PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num)
      have hs_b : Sbtw ℝ (planePt 7 0) (planePt 4 1) (planePt 1 2) :=
        hmid (by simp [planePt_ext_iff]) (PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num)
      have hs_c : Sbtw ℝ (planePt 0 7) (planePt 2 4) (planePt 4 1) :=
        hmid (by simp [planePt_ext_iff]) (PiLp.ext fun k ↦ by fin_cases k <;> simp <;> norm_num)
      have hsub_sp : stdSporadic \ {p0.1} ⊆
          {planePt 0 0, planePt 7 0, planePt 0 7, planePt 1 2, planePt 4 1, planePt 2 4} :=
        fun _ hw ↦ stdSporadic_def ▸ hw.1
      have hm := (sporadic_outer_mem_convexHull_iff hnc hs_a hs_b hs_c hsub_sp).mp hz
      exact hm.2 rfl
    have hnot_ext {q : EuclideanPlane} (hq : q = planePt 1 2 ∨ q = planePt 4 1 ∨ q = planePt 2 4) :
        q ∉ relExtremePoints stdSporadic := by
      rw [mem_relExtremePoints_iff, isRelConvex_iff, rch_def]
      rintro ⟨hqS, hrel_q⟩
      rcases hq with rfl | rfl | rfl
      · let S1 : Set EuclideanPlane := stdSporadic \ {planePt 1 2}
        have hm : planePt 1 2 ∈ convexHull ℝ S1 ∩ stdSporadic :=
          ⟨(convex_convexHull ℝ S1).segment_subset
            (subset_convexHull ℝ S1 ⟨by rw [stdSporadic_def]; simp, by simp [planePt_ext_iff]⟩)
            (subset_convexHull ℝ S1 ⟨by rw [stdSporadic_def]; simp, by simp [planePt_ext_iff]⟩)
            (x := planePt 0 0) (y := planePt 2 4)
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
              PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num⟩, hqS⟩
        exact (hrel_q.subset hm).2 rfl
      · let S2 : Set EuclideanPlane := stdSporadic \ {planePt 4 1}
        have hm : planePt 4 1 ∈ convexHull ℝ S2 ∩ stdSporadic :=
          ⟨(convex_convexHull ℝ S2).segment_subset
            (subset_convexHull ℝ S2 ⟨by rw [stdSporadic_def]; simp, by simp [planePt_ext_iff]⟩)
            (subset_convexHull ℝ S2 ⟨by rw [stdSporadic_def]; simp, by simp [planePt_ext_iff]⟩)
            (x := planePt 7 0) (y := planePt 1 2)
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
              PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num⟩, hqS⟩
        exact (hrel_q.subset hm).2 rfl
      · let S3 : Set EuclideanPlane := stdSporadic \ {planePt 2 4}
        have hm : planePt 2 4 ∈ convexHull ℝ S3 ∩ stdSporadic :=
          ⟨(convex_convexHull ℝ S3).segment_subset
            (subset_convexHull ℝ S3 ⟨by rw [stdSporadic_def]; simp, by simp [planePt_ext_iff]⟩)
            (subset_convexHull ℝ S3 ⟨by rw [stdSporadic_def]; simp, by simp [planePt_ext_iff]⟩)
            (x := planePt 0 7) (y := planePt 4 1)
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
              PiLp.ext fun k ↦ by fin_cases k <;> simp <;> norm_num⟩, hqS⟩
        exact (hrel_q.subset hm).2 rfl
    rcases mem_stdSporadic_cases (f p0).2 with h0 | h70 | h07 | hq | hq | hq
    · refine ⟨Multiplicative.ofAdd 0, ?_⟩
      simpa [ψ] using (configAut_stdSporadic_eq_one_of_fix_zero f h0).symm
    · refine ⟨Multiplicative.ofAdd 1, ?_⟩
      have hfix : (((ψ (Multiplicative.ofAdd 1))⁻¹ * f) p0).1 = planePt 0 0 := by
        have h1 : ψ (Multiplicative.ofAdd 1) p0 =
            ⟨planePt 7 0, by rw [stdSporadic_def]; simp⟩ := Subtype.ext hψ1
        have hfp0 : f p0 = ⟨planePt 7 0, by rw [stdSporadic_def]; simp⟩ := Subtype.ext h70
        rw [configAut_mul_apply, hfp0, ← h1, configAut_inv_apply, ConfigIso.symm_apply_apply]
      exact inv_mul_eq_one.mp (configAut_stdSporadic_eq_one_of_fix_zero _ hfix)
    · refine ⟨Multiplicative.ofAdd 2, ?_⟩
      have hfix : (((ψ (Multiplicative.ofAdd 2))⁻¹ * f) p0).1 = planePt 0 0 := by
        have hrot2 : ψ (Multiplicative.ofAdd 2) p0 =
            ⟨planePt 0 7, by rw [stdSporadic_def]; simp⟩ := Subtype.ext hψ2
        have hfp0 : f p0 = ⟨planePt 0 7, by rw [stdSporadic_def]; simp⟩ := Subtype.ext h07
        rw [configAut_mul_apply, hfp0, ← hrot2, configAut_inv_apply, ConfigIso.symm_apply_apply]
      exact inv_mul_eq_one.mp (configAut_stdSporadic_eq_one_of_fix_zero _ hfix)
    · exact absurd hrel (hnot_ext (Or.inl hq))
    · exact absurd hrel (hnot_ext (Or.inr (Or.inl hq)))
    · exact absurd hrel (hnot_ext (Or.inr (Or.inr hq)))
  exact (MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

/-- Every sporadic six-point configuration $S_6$ has automorphism group isomorphic to
$\mathbb{Z}/3\mathbb{Z}$. -/
theorem IsSporadicConfig.aut_equiv {X : Set EuclideanPlane} (h : IsSporadicConfig X) :
    Nonempty (ConfigAut X ≃* Multiplicative (ZMod 3)) := by
  obtain ⟨φ⟩ := configEquiv_def.mp h.configEquiv_stdSporadic
  exact ⟨φ.autMulEquiv.trans stdSporadic_aut_equiv⟩

end SporadicRealization

end Papers.arxiv_2407_17210
