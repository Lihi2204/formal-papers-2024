module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.PlanarNonEquiv
public import Papers.arxiv_2407_17210.WordLattices

/-!
# Automorphism Groups of General Diamond and Subdiamond Configurations

Formalization of the automorphism groups of $D_{p,q}$ and $I_{p,q}$ for general $(p, q)$
($\mathbb{Z}/2\mathbb{Z}$ when $p \neq q$ and $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$
when $p = q \ge 2$) from Section 4 of Carles Cardó, *Convex hull lattices point generated*
(`arXiv:2407.17210v1`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

section GeneralAutomorphismGroups

private noncomputable def reflYLin : EuclideanPlane ≃ₗ[ℝ] EuclideanPlane where
  toFun p := planePt (p 0) (-p 1)
  map_add' p q := PiLp.ext fun k ↦ by fin_cases k <;> simp; ring
  map_smul' r p := PiLp.ext fun k ↦ by fin_cases k <;> simp
  invFun q := planePt (q 0) (-q 1)
  left_inv p := PiLp.ext fun k ↦ by fin_cases k <;> simp
  right_inv q := PiLp.ext fun k ↦ by fin_cases k <;> simp

private lemma reflY_image_stdDiamond (p q : ℕ) :
    reflYLin.toAffineEquiv '' stdDiamond p q = stdDiamond p q := by
  have hsub : reflYLin.toAffineEquiv '' stdDiamond p q ⊆ stdDiamond p q := by
    rintro _ ⟨w, hw, rfl⟩
    rcases mem_stdDiamond_iff.mp hw with rfl | rfl | ⟨i, rfl⟩
    · refine mem_stdDiamond_iff.mpr (Or.inr (Or.inl (PiLp.ext fun k ↦ ?_)))
      fin_cases k <;> simp [reflYLin]
    · refine mem_stdDiamond_iff.mpr (Or.inl (PiLp.ext fun k ↦ ?_))
      fin_cases k <;> simp [reflYLin]
    · refine mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, PiLp.ext fun k ↦ ?_⟩))
      fin_cases k <;> simp [reflYLin]
  refine Subset.antisymm hsub fun w hw ↦
    ⟨reflYLin.toAffineEquiv w, hsub ⟨w, hw, rfl⟩,
      PiLp.ext fun k ↦ by fin_cases k <;> simp [reflYLin]⟩

private noncomputable def reflXLin : EuclideanPlane ≃ₗ[ℝ] EuclideanPlane where
  toFun p := planePt (-p 0) (p 1)
  map_add' p q := PiLp.ext fun k ↦ by fin_cases k <;> simp; ring
  map_smul' r p := PiLp.ext fun k ↦ by fin_cases k <;> simp
  invFun q := planePt (-q 0) (q 1)
  left_inv p := PiLp.ext fun k ↦ by fin_cases k <;> simp
  right_inv q := PiLp.ext fun k ↦ by fin_cases k <;> simp

private lemma reflX_image_stdDiamond (p : ℕ) :
    reflXLin.toAffineEquiv '' stdDiamond p p = stdDiamond p p := by
  have hsub : reflXLin.toAffineEquiv '' stdDiamond p p ⊆ stdDiamond p p := by
    rintro _ ⟨w, hw, rfl⟩
    rcases mem_stdDiamond_iff.mp hw with rfl | rfl | ⟨i, rfl⟩
    · refine mem_stdDiamond_iff.mpr (Or.inl (PiLp.ext fun k ↦ ?_))
      fin_cases k <;> simp [reflXLin]
    · refine mem_stdDiamond_iff.mpr (Or.inr (Or.inl (PiLp.ext fun k ↦ ?_)))
      fin_cases k <;> simp [reflXLin]
    · refine mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨2 * p - i.1, by omega⟩, PiLp.ext fun k ↦ ?_⟩))
      fin_cases k
      · simp only [Fin.zero_eta, LinearEquiv.coe_toAffineEquiv, reflXLin, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, planePt_apply_zero,
          Nat.cast_sub (by omega : i.1 ≤ 2 * p), Nat.cast_mul, Nat.cast_ofNat]; ring
      · simp [reflXLin]
  refine Subset.antisymm hsub fun w hw ↦
    ⟨reflXLin.toAffineEquiv w, hsub ⟨w, hw, rfl⟩,
      PiLp.ext fun k ↦ by fin_cases k <;> simp [reflXLin]⟩

private lemma stdDiamond_aut_preserves_axis {p q : ℕ} (hpq3 : 3 ≤ p + q)
    (f : ConfigAut (stdDiamond p q)) :
    (∀ y : ℝ, (hy : y = 1 ∨ y = -1) →
      (f ⟨planePt 0 y, by rcases hy with rfl | rfl <;> (rw [mem_stdDiamond_iff]; simp)⟩).1 ∈
        ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane)) ∧
    (f ⟨planePt 0 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨p, by omega⟩, by simp⟩))⟩).1 =
      planePt 0 0 ∧
    ((∀ i : Fin (p + q + 1),
        (f ⟨planePt ((i : ℝ) - p) 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))⟩).1 =
          planePt ((i : ℝ) - p) 0) ∨
      (p = q ∧ ∀ i : Fin (p + q + 1),
        (f ⟨planePt ((i : ℝ) - p) 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))⟩).1 =
          planePt (((p + q - i.1 : ℕ) : ℝ) - p) 0)) := by
  let z : Fin (p + q + 1) → EuclideanPlane := fun i ↦ planePt ((i : ℝ) - p) 0
  have hz : IsStrictCollinearChain z := isStrictCollinearChain_stdAxis (p + q + 1) p
  have hz_sub : range z ⊆ stdDiamond p q := by
    rintro _ ⟨i, rfl⟩; exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))
  let z' : Fin (p + q + 1) → EuclideanPlane := fun i ↦ (f ⟨z i, hz_sub ⟨i, rfl⟩⟩).1
  have hz' : IsStrictCollinearChain z' := isStrictCollinearChain_of_configIso f hz hz_sub
  -- Just as in `diamond_params_eq_of_stdDiamond`, `range z' = range z` since `p + q + 1 ≥ 4`!
  have hz'_y0 : ∀ i, z' i 1 = 0 := by
    have hge2 : 2 ≤ (range z' \ {planePt 0 1, planePt 0 (-1)}).ncard := by
      have hle := Set.ncard_inter_add_ncard_sdiff_eq_ncard
        (range z') {planePt 0 1, planePt 0 (-1)} (Set.finite_range z')
      have hc : (range z').ncard = p + q + 1 := by
        rw [Set.ncard_range_of_injective hz'.injective, Nat.card_fin]
      have hi : (range z' ∩ {planePt 0 1, planePt 0 (-1)}).ncard ≤ 2 :=
        (Set.ncard_le_ncard inter_subset_right (Set.toFinite _)).trans
          ((ncard_insert_le _ _).trans (by simp))
      omega
    obtain ⟨u, v, hu, hv, huv⟩ :=
      (Set.one_lt_ncard_iff (s := range z' \ {planePt 0 1, planePt 0 (-1)})
        (Set.finite_range z').sdiff).mp (by omega)
    have hsub' : range z' ⊆ stdDiamond p q := by rintro _ ⟨i, rfl⟩; exact (f _).2
    have hu0 : u 1 = 0 := by
      rcases mem_stdDiamond_iff.mp (hsub' hu.1) with rfl | rfl | ⟨_, rfl⟩
      exacts [absurd (Or.inl rfl) hu.2, absurd (Or.inr rfl) hu.2, by simp]
    have hv0 : v 1 = 0 := by
      rcases mem_stdDiamond_iff.mp (hsub' hv.1) with rfl | rfl | ⟨_, rfl⟩
      exacts [absurd (Or.inl rfl) hv.2, absurd (Or.inr rfl) hv.2, by simp]
    have huv0 : u 0 ≠ v 0 := fun h0 ↦ huv (PiLp.ext fun k ↦ by
      fin_cases k <;> [exact h0; exact hu0.trans hv0.symm])
    intro i
    have hp := (collinear_insert_pair_iff huv).mp
      (hz'.collinear_range.subset (by rintro w (rfl | rfl | rfl); exacts [hu.1, hv.1, ⟨i, rfl⟩]))
    simp only [perpLin_apply, PiLp.sub_apply, hu0, hv0] at hp
    exact (mul_eq_zero.mp (by linarith : (v 0 - u 0) * z' i 1 = 0)).resolve_left
      (sub_ne_zero.mpr huv0.symm)
  have hrange_eq : range z' = range z := by
    refine Set.eq_of_subset_of_ncard_le (fun w ⟨i, hi⟩ ↦ ?_) ?_ (Set.finite_range _)
    · subst hi
      rcases mem_stdDiamond_iff.mp (f ⟨z i, hz_sub ⟨i, rfl⟩⟩).2 with h1 | h1 | ⟨j, hj⟩
      · have h := (congrArg (· 1) h1).symm.trans (hz'_y0 i)
        rw [planePt_apply_one] at h; norm_num at h
      · have h := (congrArg (· 1) h1).symm.trans (hz'_y0 i)
        rw [planePt_apply_one] at h; norm_num at h
      · exact ⟨j, hj.symm⟩
    · rw [Set.ncard_range_of_injective hz.injective, Set.ncard_range_of_injective hz'.injective]
  have hstar_map (y : ℝ) (hy : y = 1 ∨ y = -1) :
      (f ⟨planePt 0 y, by rcases hy with rfl | rfl <;> (rw [mem_stdDiamond_iff]; simp)⟩).1 ∈
        ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane) := by
    let sy : stdDiamond p q :=
      ⟨planePt 0 y, by rcases hy with rfl | rfl <;> (rw [mem_stdDiamond_iff]; simp)⟩
    rcases mem_stdDiamond_iff.mp (f sy).2 with h1 | h1 | ⟨j, hj⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      obtain ⟨i, hi⟩ := hrange_eq.symm ▸ (mem_range_self j)
      have heq : f ⟨z i, hz_sub ⟨i, rfl⟩⟩ = f sy := Subtype.ext (hi.trans hj.symm)
      have hsy_z := congrArg (fun u : stdDiamond p q ↦ u.1 1) (EquivLike.injective f heq)
      simp only [z, sy, planePt_apply_one] at hsy_z
      rcases hy with rfl | rfl <;> norm_num at hsy_z
  have hc0 : (f ⟨planePt 0 0, mem_stdDiamond_iff.mpr
      (Or.inr (Or.inr ⟨⟨p, by omega⟩, by simp⟩))⟩).1 = planePt 0 0 := by
    let s1 : stdDiamond p q := ⟨planePt 0 1, by rw [mem_stdDiamond_iff]; simp⟩
    let sm1 : stdDiamond p q := ⟨planePt 0 (-1), by rw [mem_stdDiamond_iff]; simp⟩
    let c0 : stdDiamond p q :=
      ⟨planePt 0 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨p, by omega⟩, by simp⟩))⟩
    have hsb : Sbtw ℝ s1.1 c0.1 sm1.1 :=
      sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
        PiLp.ext fun k ↦ by
          fin_cases k <;> simp [s1, sm1, c0, AffineMap.lineMap_apply_module]; norm_num⟩,
        by simp [s1, sm1, planePt_ext_iff]; norm_num⟩
    have hfsb := f.sbtw_iff.mpr hsb
    have hf_pair : ({(f s1).1, (f sm1).1} : Set EuclideanPlane) =
        {planePt 0 1, planePt 0 (-1)} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ (rfl | rfl)
        exacts [hstar_map 1 (Or.inl rfl), hstar_map (-1) (Or.inr rfl)]
      · rw [ncard_pair hfsb.left_ne_right, ncard_pair (by simp [planePt_ext_iff]; norm_num)]
    have hseg : (f c0).1 ∈ segment ℝ (planePt 0 1) (planePt 0 (-1)) := by
      rw [← convexHull_pair, ← hf_pair, convexHull_pair]; exact hfsb.wbtw.mem_segment
    obtain ⟨t, _, htc⟩ := (segment_eq_image ℝ (planePt 0 1) (planePt 0 (-1))).subset hseg
    have hx0 := congrArg (· 0) htc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_zero] at hx0
    have hx0' : (f c0).1 0 = 0 := by linarith
    have hy0 : (f c0).1 1 = 0 := by
      have hc0_eq : c0 = ⟨z ⟨p, by omega⟩, hz_sub ⟨_, rfl⟩⟩ := Subtype.ext (by simp [c0, z])
      rw [hc0_eq]; exact hz'_y0 ⟨p, by omega⟩
    exact PiLp.ext fun k ↦ by
      fin_cases k
      · simpa [c0] using hx0'
      · simpa [c0] using hy0
  -- Bijection `e : Fin (p+q+1) ≃ Fin (p+q+1)` with `z (e i) = z' i`
  let idx : Fin (p + q + 1) → Fin (p + q + 1) := fun i ↦ (hrange_eq ▸ mem_range_self i).choose
  have hidx (i) : z (idx i) = z' i := (hrange_eq ▸ mem_range_self i).choose_spec
  let e : Fin (p + q + 1) ≃ Fin (p + q + 1) :=
    Equiv.ofBijective idx ⟨fun i j hij ↦ hz'.injective (by rw [← hidx i, ← hidx j, hij]),
      fun j ↦ by
        obtain ⟨i, hi⟩ := hrange_eq.symm ▸ mem_range_self j
        exact ⟨i, hz.injective ((hidx i).trans hi)⟩⟩
  have hsbtw_e (i j k : Fin (p + q + 1)) :
      ((i < j ∧ j < k) ∨ (k < j ∧ j < i)) ↔
        ((e i < e j ∧ e j < e k) ∨ (e k < e j ∧ e j < e i)) := by
    have h1 : Sbtw ℝ (z i) (z j) (z k) ↔ (i < j ∧ j < k) ∨ (k < j ∧ j < i) := by
      have hv : planePt 1 0 ≠ 0 := by intro h; have := congrArg (· 0) h; simp at this
      have heq (m : Fin (p + q + 1)) : z m = planePt (-(p : ℝ)) 0 + (m : ℝ) • planePt 1 0 :=
        PiLp.ext fun r ↦ by fin_cases r <;> simp [z, sub_eq_add_neg, add_comm]
      rw [heq i, heq j, heq k, sbtw_line_iff hv]
      simp only [Nat.cast_lt, Fin.lt_def]
    have h2 : Sbtw ℝ (z (e i)) (z (e j)) (z (e k)) ↔
        (e i < e j ∧ e j < e k) ∨ (e k < e j ∧ e j < e i) := by
      have hv : planePt 1 0 ≠ 0 := by intro h; have := congrArg (· 0) h; simp at this
      have heq (m : Fin (p + q + 1)) : z m = planePt (-(p : ℝ)) 0 + (m : ℝ) • planePt 1 0 :=
        PiLp.ext fun r ↦ by fin_cases r <;> simp [z, sub_eq_add_neg, add_comm]
      rw [heq (e i), heq (e j), heq (e k), sbtw_line_iff hv]
      simp only [Nat.cast_lt, Fin.lt_def]
    rw [← h1, ← h2]
    change Sbtw ℝ (z i) (z j) (z k) ↔ Sbtw ℝ (z (idx i)) (z (idx j)) (z (idx k))
    rw [hidx, hidx, hidx]
    exact (f.sbtw_iff (a := ⟨z i, hz_sub ⟨i, rfl⟩⟩) (b := ⟨z j, hz_sub ⟨j, rfl⟩⟩)
      (c := ⟨z k, hz_sub ⟨k, rfl⟩⟩)).symm
  refine ⟨hstar_map, hc0, ?_⟩
  rcases sbtw_chain_equiv_eq_id_or_rev (by omega) e hsbtw_e with hid | hrev
  · left
    intro i
    change z' i = z i
    rw [← hidx i]
    exact congrArg z (hid i)
  · right
    have hp_rev : e ⟨p, by omega⟩ = ⟨q, by omega⟩ :=
      Fin.ext (by
        have := Fin.ext_iff.mp (hrev ⟨p, by omega⟩)
        simp only [Fin.rev, Fin.val_mk] at this ⊢
        omega)
    have hz'p : z' ⟨p, by omega⟩ = planePt 0 0 := by
      convert hc0 using 2; simp [z]
    have hzp_eq : z ⟨q, by omega⟩ = planePt 0 0 := hp_rev ▸ (hidx _).trans hz'p
    have hpq_eq : p = q := by
      have h0 := congrArg (· 0) hzp_eq
      simp only [z, planePt_apply_zero] at h0
      exact Nat.cast_injective (by linarith : (p : ℝ) = q)
    refine ⟨hpq_eq, fun i ↦ ?_⟩
    change z' i = planePt (((p + q - i.1 : ℕ) : ℝ) - p) 0
    have he_idx : z (e i) = z' i := hidx i
    have hrev_val : (i.rev).1 = p + q - i.1 := by simp only [Fin.rev]; omega
    rw [← he_idx, hrev i]
    simp only [z, hrev_val]

private lemma zmod2_cases (x : Multiplicative (ZMod 2)) :
    x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 1 := by
  obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective x
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma stdDiamond_two_sbtw_class {p q : ℕ} (h2 : p + q = 2)
    {u v w : stdDiamond p q} (hsb : Sbtw ℝ u.1 v.1 w.1) :
    let s1 : stdDiamond p q := ⟨planePt 0 1, by rw [mem_stdDiamond_iff]; simp⟩
    let sm1 : stdDiamond p q := ⟨planePt 0 (-1), by rw [mem_stdDiamond_iff]; simp⟩
    let z : Fin 3 → stdDiamond p q := fun i ↦
      ⟨planePt ((i.1 : ℝ) - p) 0,
        mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨i.1, by omega⟩, rfl⟩))⟩
    let c0 : stdDiamond p q :=
      ⟨planePt 0 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨p, by omega⟩, by simp⟩))⟩
    (v = c0 ∧ ({u, w} : Set (stdDiamond p q)) = {s1, sm1}) ∨
    (v = z 1 ∧ ({u, w} : Set (stdDiamond p q)) = {z 0, z 2}) := by
  intro s1 sm1 z c0
  have hmem (x : stdDiamond p q) : x = s1 ∨ x = sm1 ∨ ∃ i : Fin 3, x = z i := by
    rcases mem_stdDiamond_iff.mp x.2 with h | h | ⟨i, hi⟩
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr ⟨⟨i.1, by omega⟩, Subtype.ext hi⟩)
  have hy_bounds (x : stdDiamond p q) : -1 ≤ x.1 1 ∧ x.1 1 ≤ 1 := by
    rcases hmem x with rfl | rfl | ⟨i, rfl⟩ <;>
      (simp only [s1, sm1, z, planePt_apply_one]; constructor <;> norm_num)
  have hy_one {x : stdDiamond p q} (hx : x.1 1 = 1) : x = s1 := by
    rcases hmem x with rfl | rfl | ⟨i, rfl⟩
    · rfl
    · simp only [sm1, planePt_apply_one] at hx; norm_num at hx
    · simp only [z, planePt_apply_one] at hx; norm_num at hx
  have hy_neg_one {x : stdDiamond p q} (hx : x.1 1 = -1) : x = sm1 := by
    rcases hmem x with rfl | rfl | ⟨i, rfl⟩
    · simp only [s1, planePt_apply_one] at hx; norm_num at hx
    · rfl
    · simp only [z, planePt_apply_one] at hx; norm_num at hx
  have hy_zero {x : stdDiamond p q} (hx : x.1 1 = 0) : ∃ i : Fin 3, x = z i := by
    rcases hmem x with rfl | rfl | ⟨i, rfl⟩
    · simp only [s1, planePt_apply_one] at hx; norm_num at hx
    · simp only [sm1, planePt_apply_one] at hx; norm_num at hx
    · exact ⟨i, rfl⟩
  obtain ⟨t, ⟨ht0, ht1⟩, htv⟩ := Sbtw.mem_image_Ioo hsb
  rw [AffineMap.lineMap_apply_module] at htv
  have hx := congrArg (· 0) htv
  have hy := congrArg (· 1) htv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy
  obtain ⟨hu_lo, hu_hi⟩ := hy_bounds u
  obtain ⟨hw_lo, hw_hi⟩ := hy_bounds w
  have hv_y0 : v.1 1 = 0 := by
    rcases hmem v with rfl | rfl | ⟨j, rfl⟩
    · exfalso
      simp only [s1, planePt_apply_one] at hy
      have h1 : 0 ≤ (1 - t) * (1 - u.1 1) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ t * (1 - w.1 1) := mul_nonneg (by linarith) (by linarith)
      have hu1 : u.1 1 = 1 := by
        have := (mul_eq_zero.mp (by linarith : (1 - t) * (1 - u.1 1) = 0)).resolve_left
          (by linarith)
        linarith
      have hw1 : w.1 1 = 1 := by
        have := (mul_eq_zero.mp (by linarith : t * (1 - w.1 1) = 0)).resolve_left ht0.ne'
        linarith
      exact hsb.left_ne_right (congrArg Subtype.val ((hy_one hu1).trans (hy_one hw1).symm))
    · exfalso
      simp only [sm1, planePt_apply_one] at hy
      have h1 : 0 ≤ (1 - t) * (u.1 1 + 1) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ t * (w.1 1 + 1) := mul_nonneg (by linarith) (by linarith)
      have hum1 : u.1 1 = -1 := by
        have := (mul_eq_zero.mp (by linarith : (1 - t) * (u.1 1 + 1) = 0)).resolve_left
          (by linarith)
        linarith
      have hwm1 : w.1 1 = -1 := by
        have := (mul_eq_zero.mp (by linarith : t * (w.1 1 + 1) = 0)).resolve_left ht0.ne'
        linarith
      exact hsb.left_ne_right
        (congrArg Subtype.val ((hy_neg_one hum1).trans (hy_neg_one hwm1).symm))
    · simp only [z, planePt_apply_one]
  obtain ⟨j, rfl⟩ := hy_zero hv_y0
  simp only [z, planePt_apply_one] at hy
  rcases hmem u with rfl | rfl | ⟨i, rfl⟩
  · rcases hmem w with rfl | rfl | ⟨k, rfl⟩
    · exact absurd rfl hsb.left_ne_right
    · simp only [s1, sm1, z, planePt_apply_zero] at hx
      refine Or.inl ⟨Subtype.ext (PiLp.ext fun r ↦ ?_), rfl⟩
      fin_cases r
      · simp only [Fin.zero_eta, z, c0, planePt_apply_zero]; linarith
      · simp only [Fin.mk_one, z, c0, planePt_apply_one]
    · exfalso; simp only [s1, z, planePt_apply_one] at hy; linarith
  · rcases hmem w with rfl | rfl | ⟨k, rfl⟩
    · simp only [s1, sm1, z, planePt_apply_zero] at hx
      refine Or.inl ⟨Subtype.ext (PiLp.ext fun r ↦ ?_), pair_comm sm1 s1⟩
      fin_cases r
      · simp only [Fin.zero_eta, z, c0, planePt_apply_zero]; linarith
      · simp only [Fin.mk_one, z, c0, planePt_apply_one]
    · exact absurd rfl hsb.left_ne_right
    · exfalso; simp only [sm1, z, planePt_apply_one] at hy; linarith
  · simp only [z, planePt_apply_one] at hy
    have hw0 : w.1 1 = 0 := (mul_eq_zero.mp (by linarith : t * w.1 1 = 0)).resolve_left ht0.ne'
    obtain ⟨k, rfl⟩ := hy_zero hw0
    have hij : i ≠ j := fun h ↦ hsb.left_ne (congrArg Subtype.val (congrArg z h))
    have hjk : j ≠ k := fun h ↦ hsb.ne_right (congrArg Subtype.val (congrArg z h))
    have hik : i ≠ k := fun h ↦ hsb.left_ne_right (congrArg Subtype.val (congrArg z h))
    simp only [z, planePt_apply_zero] at hx
    have hring : (1 - t) * ((i.1 : ℝ) - p) + t * ((k.1 : ℝ) - p) =
        (1 - t) * (i.1 : ℝ) + t * (k.1 : ℝ) - p := by ring
    have hx' : (1 - t) * (i.1 : ℝ) + t * (k.1 : ℝ) = (j.1 : ℝ) := by linarith
    have hj1 : j = 1 := by
      fin_cases j
      · exfalso
        have hi1 : (1 : ℝ) ≤ i.1 := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ hij (Fin.ext h0))
        have hk1 : (1 : ℝ) ≤ k.1 := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ hjk.symm (Fin.ext h0))
        have h1 : 0 ≤ (1 - t) * ((i.1 : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ t * ((k.1 : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
        dsimp at hx'; simp only [Nat.cast_zero] at hx'
        linarith
      · rfl
      · exfalso
        have hi1 : (i.1 : ℝ) ≤ 1 := by
          exact_mod_cast (by have := i.2; have : i.1 ≠ 2 := fun h ↦ hij (Fin.ext h); omega)
        have hk1 : (k.1 : ℝ) ≤ 1 := by
          exact_mod_cast (by have := k.2; have : k.1 ≠ 2 := fun h ↦ hjk.symm (Fin.ext h); omega)
        have h1 : 0 ≤ (1 - t) * (1 - (i.1 : ℝ)) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ t * (1 - (k.1 : ℝ)) := mul_nonneg (by linarith) (by linarith)
        dsimp at hx'
        linarith
    subst hj1
    have hi_lt := i.2
    have hk_lt := k.2
    have hi_ne1 : i.1 ≠ 1 := fun h ↦ hij (Fin.ext h)
    have hk_ne1 : k.1 ≠ 1 := fun h ↦ hjk.symm (Fin.ext h)
    have hik_val : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
    rcases (by omega : (i.1 = 0 ∧ k.1 = 2) ∨ (i.1 = 2 ∧ k.1 = 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi0 : i = 0 := Fin.ext h1
      have hk2 : k = 2 := Fin.ext h2
      subst hi0 hk2; exact Or.inr ⟨rfl, rfl⟩
    · have hi2 : i = 2 := Fin.ext h1
      have hk0 : k = 0 := Fin.ext h2
      subst hi2 hk0; exact Or.inr ⟨rfl, pair_comm (z 2) (z 0)⟩

private lemma stdDiamond_two_aut_preserves_axis {p q : ℕ} (h2 : p + q = 2) (hne : p ≠ q)
    (g : ConfigAut (stdDiamond p q)) :
    (g ⟨planePt 0 1, by rw [mem_stdDiamond_iff]; simp⟩).1 ∈
      ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane) ∧
    ∀ i : Fin (p + q + 1),
      (g ⟨planePt ((i : ℝ) - p) 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))⟩).1 =
        planePt ((i : ℝ) - p) 0 := by
  let s1 : stdDiamond p q := ⟨planePt 0 1, by rw [mem_stdDiamond_iff]; simp⟩
  let sm1 : stdDiamond p q := ⟨planePt 0 (-1), by rw [mem_stdDiamond_iff]; simp⟩
  let z : Fin 3 → stdDiamond p q := fun i ↦
    ⟨planePt ((i.1 : ℝ) - p) 0,
      mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨i.1, by omega⟩, rfl⟩))⟩
  let c0 : stdDiamond p q :=
    ⟨planePt 0 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨p, by omega⟩, by simp⟩))⟩
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    have h0 := congrArg (fun u : stdDiamond p q ↦ u.1 0) hij
    simp only [z, planePt_apply_zero] at h0
    exact Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℝ) = j.1))
  have hc0_cases : (p = 0 ∧ q = 2 ∧ c0 = z 0) ∨ (p = 2 ∧ q = 0 ∧ c0 = z 2) := by
    have h02 : (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) := by omega
    rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, Subtype.ext (by simp [c0, z])⟩
    · exact Or.inr ⟨rfl, rfl, Subtype.ext (by simp [c0, z])⟩
  have hc0_ne_z1 : c0 ≠ z 1 := by
    rcases hc0_cases with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (rw [h]; exact hz_inj.ne (by decide))
  have hs_star : Sbtw ℝ s1.1 c0.1 sm1.1 :=
    sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun r ↦ by
        fin_cases r <;> simp [s1, sm1, c0, AffineMap.lineMap_apply_module]; norm_num⟩,
      by simp [s1, sm1, planePt_ext_iff]; norm_num⟩
  have hs_ax : Sbtw ℝ (z 0).1 (z 1).1 (z 2).1 :=
    sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun r ↦ by
        fin_cases r <;> simp [z, AffineMap.lineMap_apply_module]; ring⟩,
      Subtype.coe_ne_coe.mpr (hz_inj.ne (by decide))⟩
  have hf_st : (g c0 = c0 ∧ ({g s1, g sm1} : Set (stdDiamond p q)) = {s1, sm1}) ∨
      (g c0 = z 1 ∧ ({g s1, g sm1} : Set (stdDiamond p q)) = {z 0, z 2}) :=
    stdDiamond_two_sbtw_class h2 (g.sbtw_iff.mpr hs_star)
  have hf_ax : (g (z 1) = c0 ∧ ({g (z 0), g (z 2)} : Set (stdDiamond p q)) = {s1, sm1}) ∨
      (g (z 1) = z 1 ∧ ({g (z 0), g (z 2)} : Set (stdDiamond p q)) = {z 0, z 2}) :=
    stdDiamond_two_sbtw_class h2 (g.sbtw_iff.mpr hs_ax)
  have hgc0 : g c0 = c0 ∧ ({g s1, g sm1} : Set (stdDiamond p q)) = {s1, sm1} := by
    rcases hf_st with hst | ⟨hgc0_z1, _⟩
    · exact hst
    · exfalso
      rcases hf_ax with ⟨_, hp_ax⟩ | ⟨hgz1, _⟩
      · have hz1_mem : z 1 ∈ ({s1, sm1} : Set (stdDiamond p q)) := by
          rw [← hp_ax, ← hgc0_z1]
          rcases hc0_cases with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]
        rcases hz1_mem with h | h <;>
          (have := congrArg (fun x : stdDiamond p q ↦ x.1 1) h; simp [z, s1, sm1] at this)
      · exact hc0_ne_z1 (EquivLike.injective g (hgc0_z1.trans hgz1.symm))
  have hgz1 : g (z 1) = z 1 ∧ ({g (z 0), g (z 2)} : Set (stdDiamond p q)) = {z 0, z 2} := by
    rcases hf_ax with ⟨hgz1_c0, _⟩ | hax
    · exact absurd (EquivLike.injective g (hgc0.1.trans hgz1_c0.symm)) hc0_ne_z1
    · exact hax
  have hgz02 : g (z 0) = z 0 ∧ g (z 2) = z 2 := by
    rcases hc0_cases with ⟨_, _, hc0_eq⟩ | ⟨_, _, hc0_eq⟩
    · have hz0 : g (z 0) = z 0 := hc0_eq ▸ hgc0.1
      have hm : g (z 2) ∈ ({z 0, z 2} : Set (stdDiamond p q)) :=
        hgz1.2 ▸ Or.inr (mem_singleton _)
      rcases hm with h | h
      · exact absurd (EquivLike.injective g (h.trans hz0.symm)) (hz_inj.ne (by decide))
      · exact ⟨hz0, h⟩
    · have hz2 : g (z 2) = z 2 := hc0_eq ▸ hgc0.1
      have hm : g (z 0) ∈ ({z 0, z 2} : Set (stdDiamond p q)) :=
        hgz1.2 ▸ mem_insert _ _
      rcases hm with h | h
      · exact ⟨h, hz2⟩
      · exact absurd (EquivLike.injective g (h.trans hz2.symm)) (hz_inj.ne (by decide))
  refine ⟨?_, fun i ↦ ?_⟩
  · have hm : g s1 ∈ ({s1, sm1} : Set (stdDiamond p q)) := hgc0.2 ▸ mem_insert _ _
    rcases hm with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with hi0 | hi1 | hi2
    · have hi : (⟨planePt ((i : ℝ) - p) 0,
          mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))⟩ : stdDiamond p q) = z 0 :=
        Subtype.ext (by simp [z, hi0])
      rw [hi]; exact (congrArg Subtype.val hgz02.1).trans (by simp [z, hi0])
    · have hi : (⟨planePt ((i : ℝ) - p) 0,
          mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))⟩ : stdDiamond p q) = z 1 :=
        Subtype.ext (by simp [z, hi1])
      rw [hi]; exact (congrArg Subtype.val hgz1.1).trans (by simp [z, hi1])
    · have hi : (⟨planePt ((i : ℝ) - p) 0,
          mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))⟩ : stdDiamond p q) = z 2 :=
        Subtype.ext (by simp [z, hi2])
      rw [hi]; exact (congrArg Subtype.val hgz02.2).trans (by simp [z, hi2])

/-- For $p \neq q$ with $(p, q) \notin \{(0,0), (1,0), (0,1)\}$, the automorphism group of
`stdDiamond p q` is isomorphic to $\mathbb{Z}/2\mathbb{Z}$ (generated by swapping the two star
points). -/
noncomputable def diamond_aut_equiv_of_ne {p q : ℕ}
    (hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ))) (hne : p ≠ q) :
    ConfigAut (stdDiamond p q) ≃* Multiplicative (ZMod 2) := by
  let flip : ConfigAut (stdDiamond p q) :=
    affineEquivConfigIso reflYLin.toAffineEquiv (reflY_image_stdDiamond p q)
  have hflip2 : flip ^ 2 = 1 := by
    apply ConfigIso.ext; intro x; apply Subtype.ext
    simp only [pow_succ, pow_zero, one_mul, configAut_mul_apply, configAut_one_apply, flip,
      affineEquivConfigIso_apply]
    apply PiLp.ext; intro k; fin_cases k <;> simp [reflYLin]
  let ψ : Multiplicative (ZMod 2) →* ConfigAut (stdDiamond p q) :=
    { toFun := fun k ↦ flip ^ (ZMod.val (Multiplicative.toAdd k))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hpow_mod (m : ℕ) : flip ^ m = flip ^ (m % 2) := by
          conv_lhs => rw [← Nat.div_add_mod m 2]
          rw [pow_add, pow_mul, hflip2, one_pow, one_mul]
        rw [toAdd_mul, hpow_mod, ZMod.val_add, Nat.mod_mod, ← hpow_mod, pow_add] }
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hψ0 : ψ (Multiplicative.ofAdd 0) = 1 := by
    change flip ^ (0 : ZMod 2).val = 1; rw [hv0, pow_zero]
  have hψ1 : ψ (Multiplicative.ofAdd 1) = flip := by
    change flip ^ (1 : ZMod 2).val = flip; rw [hv1, pow_one]
  let s1 : stdDiamond p q := ⟨planePt 0 1, by rw [mem_stdDiamond_iff]; simp⟩
  let sm1 : stdDiamond p q := ⟨planePt 0 (-1), by rw [mem_stdDiamond_iff]; simp⟩
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have hflip_s1 : (flip s1).1 ≠ s1.1 := by
      simp [flip, s1, reflYLin, planePt_ext_iff]; norm_num
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · rfl
    · exfalso; rw [hψ0, hψ1] at hab
      have h := congrArg (fun g : ConfigAut _ ↦ (g s1).1) hab.symm
      rw [configAut_one_apply] at h; exact hflip_s1 h
    · exfalso; rw [hψ1, hψ0] at hab
      have h := congrArg (fun g : ConfigAut _ ↦ (g s1).1) hab
      rw [configAut_one_apply] at h; exact hflip_s1 h
    · rfl
  have hψ_surj : Function.Surjective ψ := by
    intro f
    have hpq2 : 2 ≤ p + q := by
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
    have h_axis_id (g : ConfigAut (stdDiamond p q)) :
        (g s1).1 ∈ ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane) ∧
        ∀ i : Fin (p + q + 1),
          (g ⟨planePt ((i : ℝ) - p) 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))⟩).1 =
            planePt ((i : ℝ) - p) 0 := by
      by_cases hpq3 : 3 ≤ p + q
      · obtain ⟨hst, _, hax | ⟨hpq_eq, _⟩⟩ := stdDiamond_aut_preserves_axis hpq3 g
        · exact ⟨hst 1 (Or.inl rfl), hax⟩
        · exact absurd hpq_eq hne
      · exact stdDiamond_two_aut_preserves_axis (by omega) hne g
    have heq_id (g : ConfigAut (stdDiamond p q)) (hg1 : (g s1).1 = planePt 0 1) : g = 1 := by
      obtain ⟨_, hax⟩ := h_axis_id g
      have hsm1 : (g sm1).1 = planePt 0 (-1) := by
        rcases mem_stdDiamond_iff.mp (g sm1).2 with h | h | ⟨i, hi⟩
        · exact absurd (EquivLike.injective g (Subtype.ext (h.trans hg1.symm)))
            (by simp [s1, sm1, planePt_ext_iff]; norm_num)
        · exact h
        · exfalso
          have hgi := hax i
          have heq := EquivLike.injective g (Subtype.ext (hi.trans hgi.symm))
          have := congrArg (fun u : stdDiamond p q ↦ u.1 1) heq
          simp [sm1] at this
      apply ConfigIso.ext; rintro ⟨w, hw⟩; apply Subtype.ext
      simp only [configAut_one_apply]
      rcases mem_stdDiamond_iff.mp hw with rfl | rfl | ⟨i, rfl⟩
      exacts [hg1, hsm1, hax i]
    rcases (h_axis_id f).1 with hf1 | hfm1
    · exact ⟨Multiplicative.ofAdd 0, by rw [hψ0]; exact (heq_id f hf1).symm⟩
    · refine ⟨Multiplicative.ofAdd 1, ?_⟩
      have hfix : (((ψ (Multiplicative.ofAdd 1))⁻¹ * f) s1).1 = planePt 0 1 := by
        have h1 : ψ (Multiplicative.ofAdd 1) s1 = sm1 := by
          rw [hψ1]; exact Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [flip, s1, sm1,
            reflYLin])
        have hfs1 : f s1 = sm1 := Subtype.ext hfm1
        rw [configAut_mul_apply, hfs1, ← h1, configAut_inv_apply, ConfigIso.symm_apply_apply]
      exact inv_mul_eq_one.mp (heq_id _ hfix)
  exact (MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

/-- For $p \ge 2$, the symmetric diamond configuration `stdDiamond p p` ($D_{p,p}$) has
automorphism group isomorphic to the Klein four-group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ (generated by star swap and axis reversal).
-/
noncomputable def diamond_aut_equiv_of_eq {p : ℕ} (hp2 : 2 ≤ p) :
    ConfigAut (stdDiamond p p) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := by
  let flipY : ConfigAut (stdDiamond p p) :=
    affineEquivConfigIso reflYLin.toAffineEquiv (reflY_image_stdDiamond p p)
  let flipX : ConfigAut (stdDiamond p p) :=
    affineEquivConfigIso reflXLin.toAffineEquiv (reflX_image_stdDiamond p)
  have hY2 : flipY ^ 2 = 1 := by
    apply ConfigIso.ext; intro x; apply Subtype.ext
    simp only [pow_succ, pow_zero, one_mul, configAut_mul_apply, configAut_one_apply, flipY,
      affineEquivConfigIso_apply]
    apply PiLp.ext; intro k; fin_cases k <;> simp [reflYLin]
  have hX2 : flipX ^ 2 = 1 := by
    apply ConfigIso.ext; intro x; apply Subtype.ext
    simp only [pow_succ, pow_zero, one_mul, configAut_mul_apply, configAut_one_apply, flipX,
      affineEquivConfigIso_apply]
    apply PiLp.ext; intro k; fin_cases k <;> simp [reflXLin]
  have hcomm : Commute flipY flipX := by
    apply ConfigIso.ext; intro x; apply Subtype.ext
    simp only [configAut_mul_apply, flipY, flipX, affineEquivConfigIso_apply]
    apply PiLp.ext; intro k; fin_cases k <;> simp [reflYLin, reflXLin]
  let ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* ConfigAut (stdDiamond p p) :=
    { toFun := fun ab ↦
        flipY ^ (ZMod.val (Multiplicative.toAdd ab.1)) *
          flipX ^ (ZMod.val (Multiplicative.toAdd ab.2))
      map_one' := by simp
      map_mul' := fun u v ↦ by
        have hpowY (m : ℕ) : flipY ^ m = flipY ^ (m % 2) := by
          conv_lhs => rw [← Nat.div_add_mod m 2]
          rw [pow_add, pow_mul, hY2, one_pow, one_mul]
        have hpowX (m : ℕ) : flipX ^ m = flipX ^ (m % 2) := by
          conv_lhs => rw [← Nat.div_add_mod m 2]
          rw [pow_add, pow_mul, hX2, one_pow, one_mul]
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul]
        rw [hpowY, ZMod.val_add, Nat.mod_mod, ← hpowY, pow_add,
          hpowX, ZMod.val_add, Nat.mod_mod, ← hpowX, pow_add]
        calc flipY ^ ZMod.val (Multiplicative.toAdd u.1) *
              flipY ^ ZMod.val (Multiplicative.toAdd v.1) *
              (flipX ^ ZMod.val (Multiplicative.toAdd u.2) *
                flipX ^ ZMod.val (Multiplicative.toAdd v.2))
            = flipY ^ ZMod.val (Multiplicative.toAdd u.1) *
              (flipY ^ ZMod.val (Multiplicative.toAdd v.1) *
                flipX ^ ZMod.val (Multiplicative.toAdd u.2)) *
              flipX ^ ZMod.val (Multiplicative.toAdd v.2) := by group
          _ = flipY ^ ZMod.val (Multiplicative.toAdd u.1) *
              (flipX ^ ZMod.val (Multiplicative.toAdd u.2) *
                flipY ^ ZMod.val (Multiplicative.toAdd v.1)) *
              flipX ^ ZMod.val (Multiplicative.toAdd v.2) := by
              rw [(hcomm.pow_pow _ _)]
          _ = _ := by group }
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hψ00 : ψ (Multiplicative.ofAdd 0, Multiplicative.ofAdd 0) = 1 := by
    change flipY ^ (0 : ZMod 2).val * flipX ^ (0 : ZMod 2).val = 1
    rw [hv0, pow_zero, pow_zero, mul_one]
  have hψ10 : ψ (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) = flipY := by
    change flipY ^ (1 : ZMod 2).val * flipX ^ (0 : ZMod 2).val = flipY
    rw [hv1, hv0, pow_one, pow_zero, mul_one]
  have hψ01 : ψ (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) = flipX := by
    change flipY ^ (0 : ZMod 2).val * flipX ^ (1 : ZMod 2).val = flipX
    rw [hv0, hv1, pow_zero, pow_one, one_mul]
  have hψ11 : ψ (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) = flipY * flipX := by
    change flipY ^ (1 : ZMod 2).val * flipX ^ (1 : ZMod 2).val = flipY * flipX
    rw [hv1, pow_one, pow_one]
  let s1 : stdDiamond p p := ⟨planePt 0 1, by rw [mem_stdDiamond_iff]; simp⟩
  let a0 : stdDiamond p p :=
    ⟨planePt (-(p : ℝ)) 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, by simp⟩))⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hs0 (b : Multiplicative (ZMod 2)) : (ψ (Multiplicative.ofAdd 0, b) s1).1 1 = 1 := by
    rcases zmod2_cases b with rfl | rfl
    · rw [hψ00]; simp [s1]
    · rw [hψ01]; simp [flipX, s1, reflXLin]
  have hs1 (b : Multiplicative (ZMod 2)) : (ψ (Multiplicative.ofAdd 1, b) s1).1 1 = -1 := by
    rcases zmod2_cases b with rfl | rfl
    · rw [hψ10]; simp [flipY, s1, reflYLin]
    · rw [hψ11]; simp [flipY, flipX, s1, reflYLin, reflXLin]
  have ha0_0 (a : Multiplicative (ZMod 2)) :
      (ψ (a, Multiplicative.ofAdd 0) a0).1 0 = -(p : ℝ) := by
    rcases zmod2_cases a with rfl | rfl
    · rw [hψ00]; simp [a0]
    · rw [hψ10]; simp [flipY, a0, reflYLin]
  have ha0_1 (a : Multiplicative (ZMod 2)) :
      (ψ (a, Multiplicative.ofAdd 1) a0).1 0 = (p : ℝ) := by
    rcases zmod2_cases a with rfl | rfl
    · rw [hψ01]; simp [flipX, a0, reflXLin]
    · rw [hψ11]; simp [flipY, flipX, a0, reflYLin, reflXLin]
  have hψ_inj : Function.Injective ψ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hs := congrArg (fun g : ConfigAut _ ↦ (g s1).1 1) h
    have ha := congrArg (fun g : ConfigAut _ ↦ (g a0).1 0) h
    have ha_eq : a₁ = a₂ := by
      rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases a₂ with rfl | rfl
      · rfl
      · exfalso; rw [hs0, hs1] at hs; norm_num at hs
      · exfalso; rw [hs1, hs0] at hs; norm_num at hs
      · rfl
    have hb_eq : b₁ = b₂ := by
      rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl
      · rfl
      · exfalso; rw [ha0_0, ha0_1] at ha; linarith
      · exfalso; rw [ha0_1, ha0_0] at ha; linarith
      · rfl
    exact Prod.ext ha_eq hb_eq
  have hψ_surj : Function.Surjective ψ := by
    intro f
    have heq_id (g : ConfigAut (stdDiamond p p))
        (hg_s1 : (g s1).1 = planePt 0 1) (hg_a0 : (g a0).1 = planePt (-(p : ℝ)) 0) : g = 1 := by
      obtain ⟨_, _, hax | ⟨_, hrev⟩⟩ := stdDiamond_aut_preserves_axis (by omega) g
      · have hsm1 : (g ⟨planePt 0 (-1), by rw [mem_stdDiamond_iff]; simp⟩).1 =
            planePt 0 (-1) := by
          let sm1 : stdDiamond p p := ⟨planePt 0 (-1), by rw [mem_stdDiamond_iff]; simp⟩
          rcases mem_stdDiamond_iff.mp (g sm1).2 with h | h | ⟨i, hi⟩
          · exact absurd (EquivLike.injective g (Subtype.ext (h.trans hg_s1.symm)))
              (by simp [s1, sm1, planePt_ext_iff]; norm_num)
          · exact h
          · exfalso
            have heq := EquivLike.injective g (Subtype.ext (hi.trans (hax i).symm))
            have := congrArg (fun u : stdDiamond p p ↦ u.1 1) heq
            simp [sm1] at this
        apply ConfigIso.ext; rintro ⟨w, hw⟩; apply Subtype.ext
        simp only [configAut_one_apply]
        rcases mem_stdDiamond_iff.mp hw with rfl | rfl | ⟨i, rfl⟩
        exacts [hg_s1, hsm1, hax i]
      · exfalso
        have h0 := hrev ⟨0, by omega⟩
        simp only [Nat.sub_zero, Nat.cast_add] at h0
        have := congrArg (· 0) (hg_a0.symm.trans (by simpa [a0] using h0))
        simp only [planePt_apply_zero] at this
        linarith
    obtain ⟨hst, _, hax | ⟨_, hrev⟩⟩ := stdDiamond_aut_preserves_axis (by omega) f
    · rcases hst 1 (Or.inl rfl) with hf1 | hfm1
      · refine ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0), ?_⟩
        rw [hψ00]
        exact (heq_id f hf1 (by simpa [a0] using hax ⟨0, by omega⟩)).symm
      · refine ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0), ?_⟩
        rw [hψ10]
        have hg10_s1 : flipY s1 = ⟨planePt 0 (-1), by rw [mem_stdDiamond_iff]; simp⟩ :=
          Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [flipY, s1, reflYLin])
        have hg10_a0 : flipY a0 = a0 :=
          Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [flipY, a0, reflYLin])
        have h1 : ((flipY⁻¹ * f) s1).1 = planePt 0 1 := by
          rw [configAut_mul_apply,
            show f s1 = ⟨planePt 0 (-1), by rw [mem_stdDiamond_iff]; simp⟩ from Subtype.ext hfm1,
            ← hg10_s1, configAut_inv_apply, ConfigIso.symm_apply_apply]
        have h2 : ((flipY⁻¹ * f) a0).1 = planePt (-(p : ℝ)) 0 := by
          have hfa0 : f a0 = a0 := Subtype.ext (by simpa [a0] using hax ⟨0, by omega⟩)
          rw [configAut_mul_apply, hfa0, ← hg10_a0, configAut_inv_apply, ConfigIso.symm_apply_apply]
        exact inv_mul_eq_one.mp (heq_id _ h1 h2)
    · have hfa0 : (f a0).1 = planePt (p : ℝ) 0 := by
        have h0 := hrev ⟨0, by omega⟩
        simpa [a0, Nat.cast_add] using h0
      let ap : stdDiamond p p :=
        ⟨planePt (p : ℝ) 0, mem_stdDiamond_iff.mpr
          (Or.inr (Or.inr ⟨⟨p + p, by omega⟩, by simp [Nat.cast_add]⟩))⟩
      rcases hst 1 (Or.inl rfl) with hf1 | hfm1
      · refine ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 1), ?_⟩
        rw [hψ01]
        have hg01_s1 : flipX s1 = s1 :=
          Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [flipX, s1, reflXLin])
        have hg01_a0 : flipX a0 = ap :=
          Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [flipX, a0, ap, reflXLin])
        have h1 : ((flipX⁻¹ * f) s1).1 = planePt 0 1 := by
          rw [configAut_mul_apply, show f s1 = s1 from Subtype.ext hf1,
            ← hg01_s1, configAut_inv_apply, ConfigIso.symm_apply_apply]
        have h2 : ((flipX⁻¹ * f) a0).1 = planePt (-(p : ℝ)) 0 := by
          rw [configAut_mul_apply, show f a0 = ap from Subtype.ext hfa0,
            ← hg01_a0, configAut_inv_apply, ConfigIso.symm_apply_apply]
        exact inv_mul_eq_one.mp (heq_id _ h1 h2)
      · refine ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), ?_⟩
        rw [hψ11]
        let sm1 : stdDiamond p p := ⟨planePt 0 (-1), by rw [mem_stdDiamond_iff]; simp⟩
        have hg11_s1 : (flipY * flipX) s1 = sm1 :=
          Subtype.ext (PiLp.ext fun k ↦ by
            fin_cases k <;> simp [flipY, flipX, s1, sm1, reflYLin, reflXLin])
        have hg11_a0 : (flipY * flipX) a0 = ap :=
          Subtype.ext (PiLp.ext fun k ↦ by
            fin_cases k <;> simp [flipY, flipX, a0, ap, reflYLin, reflXLin])
        have h1 : (((flipY * flipX)⁻¹ * f) s1).1 = planePt 0 1 := by
          rw [configAut_mul_apply, show f s1 = sm1 from Subtype.ext hfm1,
            ← hg11_s1, configAut_inv_apply, ConfigIso.symm_apply_apply]
        have h2 : (((flipY * flipX)⁻¹ * f) a0).1 = planePt (-(p : ℝ)) 0 := by
          rw [configAut_mul_apply, show f a0 = ap from Subtype.ext hfa0,
            ← hg11_a0, configAut_inv_apply, ConfigIso.symm_apply_apply]
        exact inv_mul_eq_one.mp (heq_id _ h1 h2)
  exact (MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

/-- For $3 \le p + q$, restricting automorphisms of `stdDiamond p q` away from `(0, 0)` gives a
canonical group isomorphism `ConfigAut (stdDiamond p q) ≃* ConfigAut (stdSubdiamond p q)`. -/
noncomputable def stdDiamond_aut_mulEquiv_stdSubdiamond {p q : ℕ} (hpq3 : 3 ≤ p + q) :
    ConfigAut (stdDiamond p q) ≃* ConfigAut (stdSubdiamond p q) := by
  have hbij_sub (g : ConfigAut (stdDiamond p q)) (x : stdDiamond p q) :
      x.1 ∈ stdSubdiamond p q ↔ (g x).1 ∈ stdSubdiamond p q := by
    rw [mem_stdSubdiamond_iff, mem_stdSubdiamond_iff]
    simp only [x.2, (g x).2, true_and]
    have hc0 := (stdDiamond_aut_preserves_axis hpq3 g).2.1
    let c0 : stdDiamond p q :=
      ⟨planePt 0 0, mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨p, by omega⟩, by simp⟩))⟩
    refine not_congr ⟨fun hx0 ↦ ?_, fun hgx0 ↦ ?_⟩
    · rw [show x = c0 from Subtype.ext hx0]; exact hc0
    · exact congrArg Subtype.val (EquivLike.injective g (Subtype.ext (hgx0.trans hc0.symm)))
  have hsub_sd : stdSubdiamond p q ⊆ stdDiamond p q := fun _ h ↦ (mem_stdSubdiamond_iff.mp h).1
  let res : ConfigAut (stdDiamond p q) →* ConfigAut (stdSubdiamond p q) :=
    { toFun := fun g ↦ g.restrict hsub_sd hsub_sd (hbij_sub g)
      map_one' := by
        apply ConfigIso.ext; intro x; apply Subtype.ext; simp
      map_mul' := fun g₁ g₂ ↦ by
        apply ConfigIso.ext; intro x; apply Subtype.ext
        simp only [configAut_mul_apply, ConfigIso.restrict_apply] }
  have hres_inj : Function.Injective res := by
    intro g₁ g₂ h
    have hc₁ := (stdDiamond_aut_preserves_axis hpq3 g₁).2.1
    have hc₂ := (stdDiamond_aut_preserves_axis hpq3 g₂).2.1
    apply ConfigIso.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    by_cases hx0 : x = planePt 0 0
    · subst hx0; exact hc₁.trans hc₂.symm
    · have hsub := congrArg (fun f : ConfigAut (stdSubdiamond p q) ↦
        (f ⟨x, mem_stdSubdiamond_iff.mpr ⟨hx, hx0⟩⟩).1) h
      simpa [res] using hsub
  have hres_surj : Function.Surjective res := by
    intro f
    -- `(0,1)` and `(0,-1)` are the unique points of `stdSubdiamond p q` in no collinear triple!
    let pax : Set EuclideanPlane := stdSubdiamond p q \ {planePt 0 1, planePt 0 (-1)}
    have hpax_card : pax.ncard = p + q := by
      have hsub2 : ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane) ⊆ stdSubdiamond p q := by
        rintro _ (rfl | rfl) <;>
          exact mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp,
            by simp [planePt_ext_iff]⟩
      rw [Set.ncard_sdiff' hsub2 (stdSubdiamond_finite p q), stdSubdiamond_ncard,
        ncard_pair (by simp [planePt_ext_iff]; norm_num)]
      omega
    have hpax_col : Collinear ℝ pax :=
      (isStrictCollinearChain_stdAxis (p + q + 1) p).collinear_range.subset fun z hz ↦ by
        rcases (mem_stdSubdiamond_iff.mp hz.1).1 |> mem_stdDiamond_iff.mp with rfl | rfl | ⟨i, rfl⟩
        exacts [absurd (Or.inl rfl) hz.2, absurd (Or.inr rfl) hz.2, ⟨i, rfl⟩]
    let A : Set (stdSubdiamond p q) := Subtype.val ⁻¹' pax
    have hA_val : Subtype.val '' A = pax := by
      ext z; exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hz.1⟩, hz, rfl⟩⟩
    let T : Set EuclideanPlane := Subtype.val '' (f '' A)
    have hT_col : Collinear ℝ T := (f.collinear_iff A).mpr (hA_val ▸ hpax_col)
    have hT_card : T.ncard = p + q := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_image_of_injective _ (EquivLike.injective f),
        ← Set.ncard_image_of_injective _ Subtype.val_injective, hA_val, hpax_card]
    have hT_eq : T = pax := by
      refine Set.eq_of_subset_of_ncard_le (fun z hz ↦ ⟨Subtype.coe_image_subset _ _ hz, ?_⟩)
        (by rw [hpax_card, hT_card]) ((stdSubdiamond_finite p q).subset sdiff_subset)
      rintro (rfl | rfl)
      · exact stdSubdiamond_star_not_in_collinear_triple (Or.inl rfl)
          (Subtype.coe_image_subset _ _) hz (by rw [hT_card]; omega) hT_col
      · exact stdSubdiamond_star_not_in_collinear_triple (Or.inr rfl)
          (Subtype.coe_image_subset _ _) hz (by rw [hT_card]; omega) hT_col
    -- Parametrize `pax` strictly monotonically by `Fin (p + q)`
    let w : Fin (p + q) → EuclideanPlane := fun k ↦
      planePt ((if k.1 < p then (k.1 : ℝ) else (k.1 : ℝ) + 1) - p) 0
    have hw_strict : IsStrictCollinearChain w := by
      rw [isStrictCollinearChain_iff]
      refine ⟨planePt (-(p : ℝ)) 0, planePt 1 0,
        fun k ↦ if k.1 < p then (k.1 : ℝ) else (k.1 : ℝ) + 1,
        by intro h; have := congrArg (· 0) h; simp at this,
        fun i j hij ↦ ?_, fun k ↦ ?_⟩
      · have hij_nat : i.1 < j.1 := Fin.lt_def.mp hij
        have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij_nat
        dsimp; split_ifs <;> first | omega | linarith
      · apply PiLp.ext; intro r; fin_cases r
        · simp only [Fin.zero_eta, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            planePt_apply_zero]
          split_ifs <;> ring
        · simp only [Fin.mk_one, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            planePt_apply_one]
          split_ifs <;> simp
    have hw_mem (k : Fin (p + q)) : w k ∈ pax := by
      refine ⟨mem_stdSubdiamond_iff.mpr ⟨mem_stdDiamond_iff.mpr (Or.inr (Or.inr ?_)), ?_⟩, ?_⟩
      · by_cases hk : k.1 < p
        · exact ⟨⟨k.1, by omega⟩, by simp [w, hk]⟩
        · exact ⟨⟨k.1 + 1, by omega⟩, by simp [w, hk]⟩
      · simp only [w, ne_eq, planePt_ext_iff, and_true]
        split_ifs with hk
        · have : (k.1 : ℝ) < p := Nat.cast_lt.mpr hk; linarith
        · have : (p : ℝ) ≤ k.1 := Nat.cast_le.mpr (not_lt.mp hk); linarith
      · simp [w, planePt_ext_iff]
    have hw_range : range w = pax := by
      refine Set.eq_of_subset_of_ncard_le (by rintro _ ⟨k, rfl⟩; exact hw_mem k) ?_
        ((stdSubdiamond_finite p q).subset sdiff_subset)
      rw [Set.ncard_range_of_injective hw_strict.injective, Nat.card_fin, hpax_card]
    let w' : Fin (p + q) → EuclideanPlane := fun k ↦ (f ⟨w k, (hw_mem k).1⟩).1
    have hw'_range : range w' = range w := by
      rw [hw_range, ← hT_eq]
      ext z; simp only [T, A, mem_image, mem_preimage]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨f ⟨w k, (hw_mem k).1⟩, ⟨⟨w k, (hw_mem k).1⟩, hw_mem k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨k, hk⟩ := hw_range.symm ▸ hx
        exact ⟨k, congrArg (fun u : stdSubdiamond p q ↦ (f u).1) (Subtype.ext hk)⟩
    let idxW : Fin (p + q) → Fin (p + q) := fun k ↦ (hw'_range ▸ mem_range_self k).choose
    have hidxW (k) : w (idxW k) = w' k := (hw'_range ▸ mem_range_self k).choose_spec
    have hw'_strict : IsStrictCollinearChain w' :=
      isStrictCollinearChain_of_configIso f hw_strict (fun _ ⟨k, hk⟩ ↦ hk ▸ (hw_mem k).1)
    let eW : Fin (p + q) ≃ Fin (p + q) :=
      Equiv.ofBijective idxW
        ⟨fun i j hij ↦ hw'_strict.injective (by rw [← hidxW i, ← hidxW j, hij]),
          fun j ↦ by
            obtain ⟨i, hi⟩ := hw'_range.symm ▸ mem_range_self j
            exact ⟨i, hw_strict.injective ((hidxW i).trans hi)⟩⟩
    have hsbtw_eW (i j k : Fin (p + q)) :
        ((i < j ∧ j < k) ∨ (k < j ∧ j < i)) ↔
          ((eW i < eW j ∧ eW j < eW k) ∨ (eW k < eW j ∧ eW j < eW i)) := by
      obtain ⟨p₀, v₀, tw, hv₀, htw, hw_eq⟩ := (isStrictCollinearChain_iff w).mp hw_strict
      have h1 (a b c : Fin (p + q)) :
          Sbtw ℝ (w a) (w b) (w c) ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a) := by
        rw [hw_eq a, hw_eq b, hw_eq c, sbtw_line_iff hv₀,
          htw.lt_iff_lt, htw.lt_iff_lt, htw.lt_iff_lt, htw.lt_iff_lt]
      rw [← h1 i j k, ← h1 (eW i) (eW j) (eW k)]
      change Sbtw ℝ (w i) (w j) (w k) ↔ Sbtw ℝ (w (idxW i)) (w (idxW j)) (w (idxW k))
      rw [hidxW, hidxW, hidxW]
      exact (f.sbtw_iff (a := ⟨w i, (hw_mem i).1⟩) (b := ⟨w j, (hw_mem j).1⟩)
        (c := ⟨w k, (hw_mem k).1⟩)).symm
    let s1_sub : stdSubdiamond p q := ⟨planePt 0 1,
      mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp, by simp [planePt_ext_iff]⟩⟩
    let sm1_sub : stdSubdiamond p q := ⟨planePt 0 (-1),
      mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp, by simp [planePt_ext_iff]⟩⟩
    have hf_stars : ({(f s1_sub).1, (f sm1_sub).1} : Set EuclideanPlane) =
        {planePt 0 1, planePt 0 (-1)} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ (rfl | rfl)
        · by_contra hn
          have hm : (f s1_sub).1 ∈ T := hT_eq.symm ▸ ⟨(f s1_sub).2, hn⟩
          obtain ⟨_, ⟨x, hxA, rfl⟩, hval⟩ := hm
          have heq := EquivLike.injective f (Subtype.ext hval)
          exact hxA.2 (Or.inl (congrArg Subtype.val heq))
        · by_contra hn
          have hm : (f sm1_sub).1 ∈ T := hT_eq.symm ▸ ⟨(f sm1_sub).2, hn⟩
          obtain ⟨_, ⟨x, hxA, rfl⟩, hval⟩ := hm
          have heq := EquivLike.injective f (Subtype.ext hval)
          exact hxA.2 (Or.inr (congrArg Subtype.val heq))
      · have hne : (f s1_sub).1 ≠ (f sm1_sub).1 :=
          Subtype.coe_injective.ne <| (EquivLike.injective f).ne <| by
            simp [s1_sub, sm1_sub, Subtype.ext_iff, planePt_ext_iff]
            norm_num
        rw [ncard_pair hne, ncard_pair (by simp [planePt_ext_iff]; norm_num)]
    have hf_s1_or : (f s1_sub).1 = planePt 0 1 ∨ (f s1_sub).1 = planePt 0 (-1) := by
      have hm : (f s1_sub).1 ∈ ({(f s1_sub).1, (f sm1_sub).1} : Set EuclideanPlane) :=
        mem_insert _ _
      rw [hf_stars] at hm; exact hm
    have hf_sm1_or : (f sm1_sub).1 = planePt 0 1 ∨ (f sm1_sub).1 = planePt 0 (-1) := by
      have hm : (f sm1_sub).1 ∈ ({(f s1_sub).1, (f sm1_sub).1} : Set EuclideanPlane) :=
        mem_insert_of_mem _ (mem_singleton _)
      rw [hf_stars] at hm; exact hm
    let flipY : ConfigAut (stdDiamond p q) :=
      affineEquivConfigIso reflYLin.toAffineEquiv (reflY_image_stdDiamond p q)
    rcases sbtw_chain_equiv_eq_id_or_rev (by omega) eW hsbtw_eW with hid | hrev
    · -- Axis fixed: `f` is `res 1` or `res flipY`
      have hw_fix (k : Fin (p + q)) : w' k = w k := by
        rw [← hidxW k]; exact congrArg w (hid k)
      rcases hf_s1_or with hf1 | hfm1
      · refine ⟨1, ?_⟩
        have hfm1' : (f sm1_sub).1 = planePt 0 (-1) := by
          rcases hf_sm1_or with h | h
          · exact absurd (EquivLike.injective f (Subtype.ext (h.trans hf1.symm)))
              (by simp [s1_sub, sm1_sub, Subtype.ext_iff, planePt_ext_iff]; norm_num)
          · exact h
        apply ConfigIso.ext; rintro ⟨z, hz⟩; apply Subtype.ext
        simp only [map_one, configAut_one_apply]
        by_cases hst : z ∈ ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane)
        · rcases hst with rfl | rfl
          exacts [hf1.symm, hfm1'.symm]
        · have hzpax : z ∈ pax := ⟨hz, hst⟩
          rw [← hw_range] at hzpax
          obtain ⟨k, rfl⟩ := hzpax
          exact (hw_fix k).symm
      · refine ⟨flipY, ?_⟩
        have hfm1' : (f sm1_sub).1 = planePt 0 1 := by
          rcases hf_sm1_or with h | h
          · exact h
          · exact absurd (EquivLike.injective f (Subtype.ext (h.trans hfm1.symm)))
              (by simp [s1_sub, sm1_sub, Subtype.ext_iff, planePt_ext_iff]; norm_num)
        apply ConfigIso.ext; rintro ⟨z, hz⟩; apply Subtype.ext
        simp only [res, MonoidHom.coe_mk, OneHom.coe_mk, ConfigIso.restrict_apply, flipY,
          affineEquivConfigIso_apply]
        by_cases hst : z ∈ ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane)
        · rcases hst with rfl | rfl
          · change reflYLin.toAffineEquiv (planePt 0 1) = (f s1_sub).1
            rw [hfm1]; exact PiLp.ext fun r ↦ by fin_cases r <;> simp [reflYLin]
          · change reflYLin.toAffineEquiv (planePt 0 (-1)) = (f sm1_sub).1
            rw [hfm1']; exact PiLp.ext fun r ↦ by fin_cases r <;> simp [reflYLin]
        · have hzpax : z ∈ pax := ⟨hz, hst⟩
          rw [← hw_range] at hzpax
          obtain ⟨k, rfl⟩ := hzpax
          change reflYLin (w k) = w' k
          rw [hw_fix k]
          apply PiLp.ext; intro r; fin_cases r <;> simp [w, reflYLin]
    · -- Axis reversed: prove `p = q` via `rchOperator` on `{s1, sm1, w 0}` vs `{s1, sm1, w (N-1)}`
      have hp_eq_q : p = q := by
        let k0 : Fin (p + q) := ⟨0, by omega⟩
        let kN : Fin (p + q) := ⟨p + q - 1, by omega⟩
        -- Count points in `rchOperator _ {s1_sub, sm1_sub, w k0}` vs `w kN`
        have hrch_w (k : Fin (p + q)) (j : Fin (p + q)) :
            (⟨w j, (hw_mem j).1⟩ : stdSubdiamond p q) ∈
              rchOperator (stdSubdiamond p q)
                {s1_sub, sm1_sub, ⟨w k, (hw_mem k).1⟩} ↔
              (0 ≤ w j 0 ∧ w j 0 ≤ w k 0) ∨ (w k 0 ≤ w j 0 ∧ w j 0 ≤ 0) := by
          rw [mem_rchOperator_iff]
          simp only [image_insert_eq, image_singleton]
          constructor
          · intro hm
            obtain ⟨wt, hwt0, _, hwtsum, hwtc⟩ := exists_weights_fin
              ![planePt 0 1, planePt 0 (-1), w k]
              (by rintro _ (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]) hm
            have hx := congrArg (· 0) hwtc
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              planePt_apply_zero, mul_zero, zero_add] at hx
            have hw2_le : wt 2 ≤ 1 := by
              rw [Fin.sum_univ_three] at hwtsum; linarith [hwt0 0, hwt0 1]
            rcases le_or_gt 0 (w k 0) with hpos | hneg
            · exact Or.inl ⟨hx ▸ mul_nonneg (hwt0 2) hpos,
                hx ▸ mul_le_of_le_one_left hpos hw2_le⟩
            · have hle_neg : w k 0 ≤ wt 2 * w k 0 := by
                have hprod := mul_nonneg (sub_nonneg.mpr hw2_le) (neg_nonneg.mpr hneg.le)
                have hring : (1 - wt 2) * (-w k 0) = wt 2 * w k 0 - w k 0 := by ring
                linarith
              exact Or.inr ⟨hx ▸ hle_neg,
                hx ▸ mul_nonpos_of_nonneg_of_nonpos (hwt0 2) hneg.le⟩
          · intro hord
            let S_k : Set EuclideanPlane := {planePt 0 1, planePt 0 (-1), w k}
            have hc0_hull : planePt 0 0 ∈ convexHull ℝ S_k :=
              (convex_convexHull ℝ S_k).segment_subset
                (subset_convexHull ℝ S_k (by simp [S_k]))
                (subset_convexHull ℝ S_k (by simp [S_k]))
                (x := planePt 0 1) (y := planePt 0 (-1))
                ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
                  PiLp.ext fun r ↦ by fin_cases r <;> simp⟩
            have hwk_nz : w k 0 ≠ 0 := by
              have hne := (mem_stdSubdiamond_iff.mp (hw_mem k).1).2
              intro h0
              exact hne (PiLp.ext fun r ↦ by
                fin_cases r
                · simpa using h0
                · simp [w])
            let t := w j 0 / w k 0
            have ht0 : 0 ≤ t := by
              rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact div_nonneg h1 (by linarith)
              · exact div_nonneg_of_nonpos h2 (by linarith)
            have ht1 : t ≤ 1 := by
              rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hwk_pos : 0 < w k 0 := lt_of_le_of_ne (by linarith) hwk_nz.symm
                exact (div_le_one hwk_pos).mpr h2
              · have hwk_neg : 0 < -w k 0 := by
                  have : w k 0 < 0 := lt_of_le_of_ne (by linarith) hwk_nz
                  linarith
                dsimp [t]; rw [← neg_div_neg_eq]
                exact (div_le_one hwk_neg).mpr (by linarith)
            exact (convex_convexHull ℝ S_k).segment_subset
              (x := planePt 0 0) (y := w k) hc0_hull
              (subset_convexHull ℝ S_k (by simp [S_k]))
              ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring,
                PiLp.ext fun r ↦ by
                  fin_cases r
                  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                      planePt_apply_zero, mul_zero, zero_add]
                    exact div_mul_cancel₀ (w j 0) hwk_nz
                  · simp [w]⟩
        -- Image of `rchOperator` on `{s1_sub, sm1_sub, w k0}` under `f` hits `w kN`
        have hfk0 : f ⟨w k0, (hw_mem k0).1⟩ = ⟨w kN, (hw_mem kN).1⟩ := by
          apply Subtype.ext; change w' k0 = w kN
          have heW_k0 : w (eW k0) = w' k0 := hidxW k0
          rw [← heW_k0, hrev k0]
          exact congrArg w (Fin.ext (by simp only [Fin.rev, k0, kN]))
        have hf_set : f '' ({s1_sub, sm1_sub, ⟨w k0, (hw_mem k0).1⟩} : Set (stdSubdiamond p q)) =
            {s1_sub, sm1_sub, ⟨w kN, (hw_mem kN).1⟩} := by
          have hf_st_sub : ({f s1_sub, f sm1_sub} : Set (stdSubdiamond p q)) =
              {s1_sub, sm1_sub} := by
            ext z; simp only [mem_insert_iff, mem_singleton_iff]
            have hz := Set.ext_iff.mp hf_stars z.1
            simpa [Subtype.ext_iff] using hz
          ext z
          simp only [image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff]
          have hz := Set.ext_iff.mp hf_st_sub z
          simp only [mem_insert_iff, mem_singleton_iff] at hz
          rw [hfk0]; tauto
        have himg_rch := f.map_rchOperator {s1_sub, sm1_sub, ⟨w k0, (hw_mem k0).1⟩}
        rw [hf_set] at himg_rch
        have hcard_rch :
            (rchOperator (stdSubdiamond p q) {s1_sub, sm1_sub, ⟨w k0, (hw_mem k0).1⟩}).ncard =
              (rchOperator (stdSubdiamond p q)
                {s1_sub, sm1_sub, ⟨w kN, (hw_mem kN).1⟩}).ncard := by
          rw [← himg_rch, Set.ncard_image_of_injective _ (EquivLike.injective f)]
        -- Compare cardinalities of `hrch_w k0` and `hrch_w kN`
        have count_rch (k : Fin (p + q)) :
            (rchOperator (stdSubdiamond p q) {s1_sub, sm1_sub, ⟨w k, (hw_mem k).1⟩}).ncard =
              2 + {j : Fin (p + q) |
                (0 ≤ w j 0 ∧ w j 0 ≤ w k 0) ∨ (w k 0 ≤ w j 0 ∧ w j 0 ≤ 0)}.ncard := by
          let R := rchOperator (stdSubdiamond p q) {s1_sub, sm1_sub, ⟨w k, (hw_mem k).1⟩}
          have hs1_R : s1_sub ∈ R := (rchOperator _).le_closure _ (by simp)
          have hsm1_R : sm1_sub ∈ R := (rchOperator _).le_closure _ (by simp)
          have hsub_st : ({s1_sub, sm1_sub} : Set (stdSubdiamond p q)) ⊆ R := by
            rintro _ (rfl | rfl) <;> assumption
          have hfinR : R.Finite :=
            (Set.finite_univ_iff.mpr (stdSubdiamond_finite p q)).subset (subset_univ R)
          have hdiff_ncard : (R \ {s1_sub, sm1_sub}).ncard =
              {j : Fin (p + q) |
                (0 ≤ w j 0 ∧ w j 0 ≤ w k 0) ∨ (w k 0 ≤ w j 0 ∧ w j 0 ≤ 0)}.ncard := by
            let emb : Fin (p + q) → stdSubdiamond p q := fun j ↦ ⟨w j, (hw_mem j).1⟩
            have hemb_inj : Function.Injective emb := fun a b hab ↦
              hw_strict.injective (congrArg Subtype.val hab)
            have himg_eq : emb '' {j : Fin (p + q) |
                (0 ≤ w j 0 ∧ w j 0 ≤ w k 0) ∨ (w k 0 ≤ w j 0 ∧ w j 0 ≤ 0)} =
                R \ {s1_sub, sm1_sub} := by
              ext z; simp only [mem_image, Set.mem_ofPred_eq, mem_sdiff, mem_insert_iff,
                mem_singleton_iff, emb]
              constructor
              · rintro ⟨j, hj, rfl⟩
                exact ⟨(hrch_w k j).mpr hj, by
                  rintro (h | h) <;>
                    (have := congrArg (fun u : stdSubdiamond p q ↦ u.1 1) h;
                     simp [w, s1_sub, sm1_sub] at this)⟩
              · rintro ⟨hzR, hnot_st⟩
                have hzpax : z.1 ∈ pax := ⟨z.2, by
                  rintro (h | h)
                  · exact hnot_st (Or.inl (Subtype.ext h))
                  · exact hnot_st (Or.inr (Subtype.ext h))⟩
                obtain ⟨j, hj⟩ := hw_range.symm ▸ hzpax
                have hzj : z = ⟨w j, (hw_mem j).1⟩ := Subtype.ext hj.symm
                exact ⟨j, (hrch_w k j).mp (hzj ▸ hzR), hzj.symm⟩
            rw [← himg_eq, Set.ncard_image_of_injective _ hemb_inj]
          have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub_st hfinR
          rw [ncard_pair (by simp [s1_sub, sm1_sub, Subtype.ext_iff, planePt_ext_iff]; norm_num),
            hdiff_ncard] at hadd
          dsimp [R] at hadd; omega
        rw [count_rch k0, count_rch kN] at hcard_rch
        have hcard_set :
            {j : Fin (p + q) |
              (0 ≤ w j 0 ∧ w j 0 ≤ w k0 0) ∨ (w k0 0 ≤ w j 0 ∧ w j 0 ≤ 0)}.ncard =
            {j : Fin (p + q) |
              (0 ≤ w j 0 ∧ w j 0 ≤ w kN 0) ∨ (w kN 0 ≤ w j 0 ∧ w j 0 ≤ 0)}.ncard := by omega
        by_cases hp0 : p = 0
        · subst hp0
          have hL : {j : Fin (0 + q) |
              (0 ≤ w j 0 ∧ w j 0 ≤ w k0 0) ∨ (w k0 0 ≤ w j 0 ∧ w j 0 ≤ 0)} = {k0} := by
            ext j
            simp only [Set.mem_ofPred_eq, mem_singleton_iff, w, planePt_apply_zero,
              Nat.not_lt_zero, ↓reduceIte, Nat.cast_zero, sub_zero, k0]
            constructor
            · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;>
                (have : (j.1 : ℝ) ≤ 0 := by linarith
                 exact Fin.ext (Nat.eq_zero_of_le_zero (by exact_mod_cast this)))
            · rintro rfl; simp
          have hR : {j : Fin (0 + q) |
              (0 ≤ w j 0 ∧ w j 0 ≤ w kN 0) ∨ (w kN 0 ≤ w j 0 ∧ w j 0 ≤ 0)} = univ := by
            ext j
            simp only [Set.mem_ofPred_eq, mem_univ, iff_true, w, planePt_apply_zero,
              Nat.not_lt_zero, ↓reduceIte, Nat.cast_zero, sub_zero, kN]
            left
            have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
            have hj_le : (j.1 : ℝ) ≤ ((0 + q - 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (by omega)
            exact ⟨by linarith, by linarith⟩
          rw [hL, hR, ncard_singleton, ncard_univ, Nat.card_fin] at hcard_set
          omega
        · by_cases hq0 : q = 0
          · subst hq0
            have hL : {j : Fin (p + 0) |
                (0 ≤ w j 0 ∧ w j 0 ≤ w k0 0) ∨ (w k0 0 ≤ w j 0 ∧ w j 0 ≤ 0)} = univ := by
              ext j; simp only [Set.mem_ofPred_eq, mem_univ, iff_true, w, planePt_apply_zero, k0]
              have hjp : j.1 < p := by omega
              have h0p : (0 : ℕ) < p := by omega
              simp only [hjp, h0p, ↓reduceIte, Nat.cast_zero, zero_sub]
              right
              have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
              have hle : (j.1 : ℝ) ≤ p := Nat.cast_le.mpr hjp.le
              exact ⟨by linarith, by linarith⟩
            have hR : {j : Fin (p + 0) |
                (0 ≤ w j 0 ∧ w j 0 ≤ w kN 0) ∨ (w kN 0 ≤ w j 0 ∧ w j 0 ≤ 0)} = {kN} := by
              ext j
              simp only [Set.mem_ofPred_eq, mem_singleton_iff, w, planePt_apply_zero, kN]
              have hjp : j.1 < p := by omega
              have hNp : p + 0 - 1 < p := by omega
              simp only [hjp, hNp, ↓reduceIte]
              constructor
              · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                · have : (p : ℝ) ≤ j.1 := by linarith
                  have : p ≤ j.1 := by exact_mod_cast this
                  omega
                · have : ((p + 0 - 1 : ℕ) : ℝ) ≤ j.1 := by linarith
                  have : p - 1 ≤ j.1 := by exact_mod_cast this
                  exact Fin.ext (by dsimp; omega)
              · rintro rfl; right
                have : ((p + 0 - 1 : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
                exact ⟨le_rfl, by linarith⟩
            rw [hL, hR, ncard_univ, Nat.card_fin, ncard_singleton] at hcard_set
            omega
          · -- `p ≥ 1` and `q ≥ 1`: compare `{j | j.1 < p}` vs `{j | p ≤ j.1}`
            have hL : {j : Fin (p + q) |
                (0 ≤ w j 0 ∧ w j 0 ≤ w k0 0) ∨ (w k0 0 ≤ w j 0 ∧ w j 0 ≤ 0)} =
                {j : Fin (p + q) | j.1 < p} := by
              ext j; simp only [Set.mem_ofPred_eq, w, planePt_apply_zero, k0]
              have h0p : (0 : ℕ) < p := by omega
              simp only [h0p, ↓reduceIte, Nat.cast_zero, zero_sub]
              split_ifs with hjp
              · simp only [hjp, iff_true]; right
                have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
                have hle : (j.1 : ℝ) ≤ p := Nat.cast_le.mpr hjp.le
                exact ⟨by linarith, by linarith⟩
              · simp only [hjp, iff_false, not_or, not_and]
                have hge : (p : ℝ) ≤ j.1 := Nat.cast_le.mpr (not_lt.mp hjp)
                have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr h0p
                exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
            have hR : {j : Fin (p + q) |
                (0 ≤ w j 0 ∧ w j 0 ≤ w kN 0) ∨ (w kN 0 ≤ w j 0 ∧ w j 0 ≤ 0)} =
                {j : Fin (p + q) | p ≤ j.1} := by
              ext j; simp only [Set.mem_ofPred_eq, w, planePt_apply_zero, kN]
              have hNp : ¬ (p + q - 1 < p) := by omega
              have hN_val : ((p + q - 1 : ℕ) : ℝ) + 1 - p = q := by
                rw [Nat.cast_sub (by omega : 1 ≤ p + q), Nat.cast_add, Nat.cast_one]; ring
              simp only [hNp, ↓reduceIte, hN_val]
              split_ifs with hjp
              · have hnot : ¬ (p ≤ j.1) := not_le.mpr hjp
                simp only [hnot, iff_false, not_or, not_and]
                have hlt : (j.1 : ℝ) < p := Nat.cast_lt.mpr hjp
                have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
                exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
              · have hge : p ≤ j.1 := not_lt.mp hjp
                simp only [hge, iff_true]; left
                have hge' : (p : ℝ) ≤ j.1 := Nat.cast_le.mpr hge
                have hle' : (j.1 : ℝ) + 1 ≤ p + q := by exact_mod_cast j.2
                exact ⟨by linarith, by linarith⟩
            have hcard_lt : {j : Fin (p + q) | j.1 < p}.ncard = p := by
              let f1 : Fin p → Fin (p + q) := fun i ↦ ⟨i.1, by omega⟩
              have hf1 : f1 '' univ = {j : Fin (p + q) | j.1 < p} := by
                ext j; simp only [mem_image, mem_univ, true_and, Set.mem_ofPred_eq, f1]
                exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩⟩
              rw [← hf1, Set.ncard_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
                ncard_univ, Nat.card_fin]
            have hcard_ge : {j : Fin (p + q) | p ≤ j.1}.ncard = q := by
              let f2 : Fin q → Fin (p + q) := fun i ↦ ⟨p + i.1, by omega⟩
              have hf2 : f2 '' univ = {j : Fin (p + q) | p ≤ j.1} := by
                ext j; simp only [mem_image, mem_univ, true_and, Set.mem_ofPred_eq, f2]
                exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Nat.le_add_right p i.1,
                  fun hj ↦ ⟨⟨j.1 - p, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
              rw [← hf2, Set.ncard_image_of_injective _
                (fun a b h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))),
                ncard_univ, Nat.card_fin]
            rw [hL, hR, hcard_lt, hcard_ge] at hcard_set
            exact hcard_set
      subst hp_eq_q
      let flipX : ConfigAut (stdDiamond p p) :=
        affineEquivConfigIso reflXLin.toAffineEquiv (reflX_image_stdDiamond p)
      have hw_rev (k : Fin (p + p)) : w' k = reflXLin (w k) := by
        rw [← hidxW k]
        have hrev_k : (eW k).1 = p + p - 1 - k.1 := by
          have := Fin.ext_iff.mp (hrev k); simp only [Fin.rev] at this; omega
        change w (eW k) = reflXLin (w k)
        apply PiLp.ext; intro r; fin_cases r
        · simp only [Fin.zero_eta, w, hrev_k, reflXLin, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, planePt_apply_zero]
          split_ifs with h1 h2 h2
          · omega
          · rw [Nat.cast_sub (by omega : k.1 ≤ p + p - 1),
              Nat.cast_sub (by omega : 1 ≤ p + p), Nat.cast_add, Nat.cast_one]; ring
          · rw [Nat.cast_sub (by omega : k.1 ≤ p + p - 1),
              Nat.cast_sub (by omega : 1 ≤ p + p), Nat.cast_add, Nat.cast_one]; ring
          · omega
        · simp [w, reflXLin]
      rcases hf_s1_or with hf1 | hfm1
      · refine ⟨flipX, ?_⟩
        have hfm1' : (f sm1_sub).1 = planePt 0 (-1) := by
          rcases hf_sm1_or with h | h
          · exact absurd (EquivLike.injective f (Subtype.ext (h.trans hf1.symm)))
              (by simp [s1_sub, sm1_sub, Subtype.ext_iff, planePt_ext_iff]; norm_num)
          · exact h
        apply ConfigIso.ext; rintro ⟨z, hz⟩; apply Subtype.ext
        simp only [res, MonoidHom.coe_mk, OneHom.coe_mk, ConfigIso.restrict_apply, flipX,
          affineEquivConfigIso_apply]
        by_cases hst : z ∈ ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane)
        · rcases hst with rfl | rfl
          · change reflXLin.toAffineEquiv (planePt 0 1) = (f s1_sub).1
            rw [hf1]; exact PiLp.ext fun r ↦ by fin_cases r <;> simp [reflXLin]
          · change reflXLin.toAffineEquiv (planePt 0 (-1)) = (f sm1_sub).1
            rw [hfm1']; exact PiLp.ext fun r ↦ by fin_cases r <;> simp [reflXLin]
        · have hzpax : z ∈ pax := ⟨hz, hst⟩
          rw [← hw_range] at hzpax
          obtain ⟨k, rfl⟩ := hzpax
          exact (hw_rev k).symm
      · refine ⟨flipY * flipX, ?_⟩
        have hfm1' : (f sm1_sub).1 = planePt 0 1 := by
          rcases hf_sm1_or with h | h
          · exact h
          · exact absurd (EquivLike.injective f (Subtype.ext (h.trans hfm1.symm)))
              (by simp [s1_sub, sm1_sub, Subtype.ext_iff, planePt_ext_iff]; norm_num)
        apply ConfigIso.ext; rintro ⟨z, hz⟩; apply Subtype.ext
        simp only [res, MonoidHom.coe_mk, OneHom.coe_mk, ConfigIso.restrict_apply,
          configAut_mul_apply, flipY, flipX, affineEquivConfigIso_apply]
        by_cases hst : z ∈ ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane)
        · rcases hst with rfl | rfl
          · change reflYLin.toAffineEquiv (reflXLin.toAffineEquiv (planePt 0 1)) = (f s1_sub).1
            rw [hfm1]; exact PiLp.ext fun r ↦ by fin_cases r <;> simp [reflYLin, reflXLin]
          · change reflYLin.toAffineEquiv (reflXLin.toAffineEquiv (planePt 0 (-1))) = (f sm1_sub).1
            rw [hfm1']; exact PiLp.ext fun r ↦ by fin_cases r <;> simp [reflYLin, reflXLin]
        · have hzpax : z ∈ pax := ⟨hz, hst⟩
          rw [← hw_range] at hzpax
          obtain ⟨k, rfl⟩ := hzpax
          change reflYLin (reflXLin (w k)) = w' k
          rw [hw_rev k]
          exact PiLp.ext fun r ↦ by fin_cases r <;> simp [w, reflYLin, reflXLin]
  exact MulEquiv.ofBijective res ⟨hres_inj, hres_surj⟩

/-- For $p \neq q$ with $3 \le p + q$ (i.e., excluding $\{p, q\} = \{0, 2\}$), the automorphism
group of `stdSubdiamond p q` is isomorphic to $\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def subdiamond_aut_equiv_of_ne {p q : ℕ} (hpq3 : 3 ≤ p + q) (hne : p ≠ q) :
    ConfigAut (stdSubdiamond p q) ≃* Multiplicative (ZMod 2) :=
  (stdDiamond_aut_mulEquiv_stdSubdiamond hpq3).symm.trans
    (diamond_aut_equiv_of_ne
      (by simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or]; omega) hne)

/-- For $p \ge 2$, the symmetric subdiamond configuration `stdSubdiamond p p` ($I_{p,p}$) has
automorphism group isomorphic to $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def subdiamond_aut_equiv_of_eq {p : ℕ} (hp2 : 2 ≤ p) :
    ConfigAut (stdSubdiamond p p) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (stdDiamond_aut_mulEquiv_stdSubdiamond (by omega)).symm.trans (diamond_aut_equiv_of_eq hp2)

end GeneralAutomorphismGroups

end Papers.arxiv_2407_17210
