module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.PlanarRealizations
public import Papers.arxiv_2407_17210.LatticeEquivalence
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.List.Infix
import Mathlib.GroupTheory.Perm.Fin

/-!
# Small Diamond/Subdiamond Automorphisms and Factor-Word Lattices

Formalization of the automorphism groups of $I_{1,1}$ ($S_4$, order $24$), $D_{1,1}$
(`DihedralGroup 4`, order $8$), and $I_{0,2}$ ($S_3$, order $6$), together with the Section 4
factor-word lattice characterizations $\mathscr{K}^2(L_n) \cong \mathcal{W}_n$ and
$\mathscr{K}^2(T_n) \cong \mathcal{C}_2 \times \mathcal{W}_n$ from Carles Cardó, *Convex hull
lattices point generated* (`arXiv:2407.17210v1`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

section AutomorphismGroups

/-- For any configuration `X` in convex position, every subset is relatively convex, so
`ConfigAut X` is canonically isomorphic to the full symmetric group `Equiv.Perm X`. -/
def configAutMulEquivPermOfInConvexPosition {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : InConvexPosition X) : ConfigAut X ≃* Equiv.Perm X where
  toFun f := f.toEquiv
  invFun σ :=
    { toEquiv := σ
      map_rchOperator' := fun A ↦ by
        have hid (B : Set X) : rchOperator X B = B :=
          Subset.antisymm (fun x hx ↦ by_contra fun hxB ↦
            (inConvexPosition_iff.mp hX) x.1 x.2
              (convexHull_mono (s := Subtype.val '' B) (t := X \ {x.1})
                (fun _ ⟨y, hyB, hyval⟩ ↦ by
                  rw [mem_sdiff, mem_singleton_iff]
                  exact ⟨hyval ▸ y.2, fun h ↦ hxB (Subtype.ext (hyval.trans h) ▸ hyB)⟩)
                (mem_rchOperator_iff.mp hx)))
            ((rchOperator X).le_closure B)
        rw [hid, hid] }
  left_inv f := by apply ConfigIso.ext; intro x; exact ConfigIso.mk_apply _ _ x
  right_inv _ := rfl
  map_mul' f g := by
    apply Equiv.ext; intro x
    change (f * g) x = f (g x)
    exact configAut_mul_apply f g x

/-- The subdiamond configuration `stdI11` ($I_{1,1}$, four points in convex position) has
automorphism group isomorphic to the symmetric group `Equiv.Perm stdI11` of order $4! = 24$. -/
def subdiamond_one_one_aut_equiv : ConfigAut stdI11 ≃* Equiv.Perm stdI11 :=
  configAutMulEquivPermOfInConvexPosition inConvexPosition_stdI11

/-- The automorphism group of `stdI11` has cardinality $24$. -/
theorem subdiamond_one_one_aut_card : Nat.card (ConfigAut stdI11) = 24 := by
  let v4 : Fin 4 → EuclideanPlane := ![planePt (-1) 0, planePt 1 0, planePt 0 1, planePt 0 (-1)]
  have hv4_inj : Function.Injective v4 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by simp [v4, planePt_ext_iff]; norm_num) |
        exact absurd hij (by simp [v4, planePt_ext_iff])
  have hv4_rg : range v4 = stdI11 := by
    rw [stdI11_def]; ext q; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [v4] at hi <;> simp [hi],
      by rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩
  let e4 : Fin 4 ≃ stdI11 :=
    Equiv.ofBijective (fun i ↦ ⟨v4 i, by rw [← hv4_rg]; exact mem_range_self i⟩)
      ⟨fun i j hij ↦ hv4_inj (congrArg Subtype.val hij),
       fun ⟨q, hq⟩ ↦ by obtain ⟨i, rfl⟩ := hv4_rg.symm ▸ hq; exact ⟨i, rfl⟩⟩
  rw [Nat.card_congr (subdiamond_one_one_aut_equiv.toEquiv.trans (Equiv.permCongr e4.symm)),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

private noncomputable def rot90Lin : EuclideanPlane ≃ₗ[ℝ] EuclideanPlane where
  toFun p := planePt (-p 1) (p 0)
  map_add' p q := PiLp.ext fun k ↦ by fin_cases k <;> simp; ring
  map_smul' r p := PiLp.ext fun k ↦ by fin_cases k <;> simp
  invFun q := planePt (q 1) (-q 0)
  left_inv p := PiLp.ext fun k ↦ by fin_cases k <;> simp
  right_inv q := PiLp.ext fun k ↦ by fin_cases k <;> simp

private noncomputable def reflYLin : EuclideanPlane ≃ₗ[ℝ] EuclideanPlane where
  toFun p := planePt (p 0) (-p 1)
  map_add' p q := PiLp.ext fun k ↦ by fin_cases k <;> simp; ring
  map_smul' r p := PiLp.ext fun k ↦ by fin_cases k <;> simp
  invFun q := planePt (q 0) (-q 1)
  left_inv p := PiLp.ext fun k ↦ by fin_cases k <;> simp
  right_inv q := PiLp.ext fun k ↦ by fin_cases k <;> simp

private noncomputable def rotPow : ℕ → (EuclideanPlane ≃ₗ[ℝ] EuclideanPlane)
  | 0 => LinearEquiv.refl ℝ EuclideanPlane
  | n + 1 => (rotPow n).trans rot90Lin

private lemma rotPow_add (m n : ℕ) (p : EuclideanPlane) :
    rotPow (m + n) p = rotPow m (rotPow n p) := by
  induction m with
  | zero => rw [Nat.zero_add]; simp [rotPow]
  | succ m ih => rw [Nat.succ_add]; dsimp [rotPow]; simp [ih]

private lemma rotPow_four (p : EuclideanPlane) : rotPow 4 p = p :=
  PiLp.ext fun k ↦ by fin_cases k <;> simp [rotPow, rot90Lin]

private lemma rotPow_mul_four (q : ℕ) (p : EuclideanPlane) : rotPow (4 * q) p = p := by
  induction q with
  | zero => simp [rotPow]
  | succ q ih => rw [Nat.mul_succ, add_comm, rotPow_add, rotPow_four, ih]

private lemma rotPow_mod (n : ℕ) (p : EuclideanPlane) : rotPow (n % 4) p = rotPow n p := by
  conv_rhs => rw [← Nat.mod_add_div n 4, rotPow_add, rotPow_mul_four]

private lemma rot90_reflY (p : EuclideanPlane) :
    rot90Lin (reflYLin p) = reflYLin (rotPow 3 p) :=
  PiLp.ext fun k ↦ by fin_cases k <;> simp [rotPow, rot90Lin, reflYLin]

private lemma rotPow_reflY (m : ℕ) (p : EuclideanPlane) :
    rotPow m (reflYLin p) = reflYLin (rotPow (3 * m) p) := by
  induction m with
  | zero => simp [rotPow]
  | succ m ih =>
    dsimp [rotPow]
    rw [ih, rot90_reflY, ← rotPow_add]
    have hmul : 3 + 3 * m = 3 * (m + 1) := by ring
    rw [hmul]

private lemma reflY_invol (p : EuclideanPlane) : reflYLin (reflYLin p) = p :=
  PiLp.ext fun k ↦ by fin_cases k <;> simp [reflYLin]

private noncomputable def dihedralD11Affine :
    DihedralGroup 4 → (EuclideanPlane ≃ᵃ[ℝ] EuclideanPlane)
  | .r k => (rotPow k.val).toAffineEquiv
  | .sr k => ((rotPow k.val).trans reflYLin).toAffineEquiv

private lemma dihedralD11Affine_apply_comp (g₁ g₂ : DihedralGroup 4) (p : EuclideanPlane) :
    dihedralD11Affine (g₁ * g₂) p = dihedralD11Affine g₁ (dihedralD11Affine g₂ p) := by
  rcases g₁ with i | i <;> rcases g₂ with j | j
  · rw [DihedralGroup.r_mul_r]
    dsimp [dihedralD11Affine]
    rw [show (i + j).val = (i.val + j.val) % 4 by fin_cases i <;> fin_cases j <;> rfl,
      rotPow_mod, rotPow_add]
  · rw [DihedralGroup.r_mul_sr]
    dsimp [dihedralD11Affine]
    rw [show (j - i).val = (3 * i.val + j.val) % 4 by fin_cases i <;> fin_cases j <;> rfl,
      rotPow_mod, rotPow_add, ← rotPow_reflY]
  · rw [DihedralGroup.sr_mul_r]
    dsimp [dihedralD11Affine]
    rw [show (i + j).val = (i.val + j.val) % 4 by fin_cases i <;> fin_cases j <;> rfl,
      rotPow_mod, rotPow_add]
  · rw [DihedralGroup.sr_mul_sr]
    dsimp [dihedralD11Affine]
    conv_rhs => rw [rotPow_reflY, reflY_invol]
    rw [show (j - i).val = (3 * i.val + j.val) % 4 by fin_cases i <;> fin_cases j <;> rfl,
      rotPow_mod, rotPow_add]

private lemma dihedralD11Affine_image (g : DihedralGroup 4) :
    dihedralD11Affine g '' stdD11 = stdD11 := by
  have hsub (h : DihedralGroup 4) : dihedralD11Affine h '' stdD11 ⊆ stdD11 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [stdD11_def] at hp ⊢
    rcases h with i | i <;> fin_cases i <;> rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp [dihedralD11Affine, ZMod.val, rotPow, rot90Lin, reflYLin]
      simp [planePt_ext_iff]
  refine Subset.antisymm (hsub g) fun p hp ↦ ⟨dihedralD11Affine g⁻¹ p, hsub g⁻¹ ⟨p, hp, rfl⟩, ?_⟩
  rw [← dihedralD11Affine_apply_comp, mul_inv_cancel]
  rfl

private lemma mem_stdD11_cases {q : EuclideanPlane} (hq : q ∈ stdD11) :
    q = planePt (-1) 0 ∨ q = planePt 0 0 ∨ q = planePt 1 0 ∨
      q = planePt 0 1 ∨ q = planePt 0 (-1) := by
  rwa [stdD11_def] at hq

private noncomputable def diamondD11Hom : DihedralGroup 4 →* ConfigAut stdD11 where
  toFun g := affineEquivConfigIso (dihedralD11Affine g) (dihedralD11Affine_image g)
  map_one' := by
    apply ConfigIso.ext; intro x; apply Subtype.ext
    simp only [configAut_one_apply, affineEquivConfigIso_apply]
    rfl
  map_mul' g₁ g₂ := by
    apply ConfigIso.ext; intro x; apply Subtype.ext
    simp only [configAut_mul_apply, affineEquivConfigIso_apply]
    exact dihedralD11Affine_apply_comp g₁ g₂ x.1

private lemma diamondD11Hom_injective : Function.Injective diamondD11Hom := by
  intro g₁ g₂ h
  let e10 : stdD11 := ⟨planePt 1 0, by rw [stdD11_def]; simp⟩
  let e01 : stdD11 := ⟨planePt 0 1, by rw [stdD11_def]; simp⟩
  have h1 := congrArg (fun f : ConfigAut stdD11 ↦ (f e10).1) h
  have h2 := congrArg (fun f : ConfigAut stdD11 ↦ (f e01).1) h
  simp only [diamondD11Hom, MonoidHom.coe_mk, OneHom.coe_mk, affineEquivConfigIso_apply] at h1 h2
  rcases g₁ with i | i <;> rcases g₂ with j | j <;> fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso
       have h10 := congrArg (· 0) h1
       have h11 := congrArg (· 1) h1
       have h20 := congrArg (· 0) h2
       have h21 := congrArg (· 1) h2
       dsimp [e10, dihedralD11Affine, ZMod.val, rotPow, rot90Lin, reflYLin] at h10 h11
       dsimp [e01, dihedralD11Affine, ZMod.val, rotPow, rot90Lin, reflYLin] at h20 h21
       simp only [planePt_apply_zero, planePt_apply_one] at h10 h11 h20 h21
       linarith)

private lemma stdD11_mid_eq_origin {u v w : stdD11} (hsb : Sbtw ℝ u.1 v.1 w.1) :
    v.1 = planePt 0 0 := by
  have hsq_le (z : stdD11) : z.1 0 ^ 2 + z.1 1 ^ 2 ≤ 1 := by
    rcases mem_stdD11_cases z.2 with hz | hz | hz | hz | hz <;> (rw [hz]; simp)
  have huw_pos : 0 < (u.1 0 - w.1 0) ^ 2 + (u.1 1 - w.1 1) ^ 2 := by
    by_contra hle
    have h0 : u.1 0 = w.1 0 := by nlinarith [sq_nonneg (u.1 0 - w.1 0), sq_nonneg (u.1 1 - w.1 1)]
    have h1 : u.1 1 = w.1 1 := by nlinarith [sq_nonneg (u.1 0 - w.1 0), sq_nonneg (u.1 1 - w.1 1)]
    exact hsb.left_ne_right (PiLp.ext fun k ↦ by fin_cases k <;> assumption)
  obtain ⟨t, ⟨ht0, ht1⟩, htv⟩ := Sbtw.mem_image_Ioo hsb
  have hv0 : v.1 0 = (1 - t) * u.1 0 + t * w.1 0 := by
    have := congrArg (· 0) htv.symm; simpa [AffineMap.lineMap_apply_module] using this
  have hv1 : v.1 1 = (1 - t) * u.1 1 + t * w.1 1 := by
    have := congrArg (· 1) htv.symm; simpa [AffineMap.lineMap_apply_module] using this
  have hv_lt : v.1 0 ^ 2 + v.1 1 ^ 2 < 1 := by
    have hid : v.1 0 ^ 2 + v.1 1 ^ 2 =
        (1 - t) * (u.1 0 ^ 2 + u.1 1 ^ 2) + t * (w.1 0 ^ 2 + w.1 1 ^ 2) -
          t * (1 - t) * ((u.1 0 - w.1 0) ^ 2 + (u.1 1 - w.1 1) ^ 2) := by
      rw [hv0, hv1]; ring
    have hp3 : 0 < t * (1 - t) * ((u.1 0 - w.1 0) ^ 2 + (u.1 1 - w.1 1) ^ 2) :=
      mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) huw_pos
    have hu1 : (1 - t) * (u.1 0 ^ 2 + u.1 1 ^ 2) ≤ 1 - t :=
      mul_le_of_le_one_right (sub_pos.mpr ht1).le (hsq_le u)
    have hw1 : t * (w.1 0 ^ 2 + w.1 1 ^ 2) ≤ t :=
      mul_le_of_le_one_right ht0.le (hsq_le w)
    linarith
  rcases mem_stdD11_cases v.2 with hv | hv | hv | hv | hv
  · exfalso; rw [hv] at hv_lt; simp at hv_lt
  · exact hv
  · exfalso; rw [hv] at hv_lt; simp at hv_lt
  · exfalso; rw [hv] at hv_lt; simp at hv_lt
  · exfalso; rw [hv] at hv_lt; simp at hv_lt

private lemma diamondD11Hom_surjective : Function.Surjective diamondD11Hom := by
  intro f
  let c0 : stdD11 := ⟨planePt 0 0, by rw [stdD11_def]; simp⟩
  let p10 : stdD11 := ⟨planePt 1 0, by rw [stdD11_def]; simp⟩
  let pm10 : stdD11 := ⟨planePt (-1) 0, by rw [stdD11_def]; simp⟩
  let p01 : stdD11 := ⟨planePt 0 1, by rw [stdD11_def]; simp⟩
  let p0m1 : stdD11 := ⟨planePt 0 (-1), by rw [stdD11_def]; simp⟩
  have hp10_01 : p10 ≠ p01 := by simp [p10, p01, Subtype.ext_iff, planePt_ext_iff]
  have hp01_c0 : p01 ≠ c0 := by simp [p01, c0, Subtype.ext_iff, planePt_ext_iff]
  have hp10_c0 : p10 ≠ c0 := by simp [p10, c0, Subtype.ext_iff, planePt_ext_iff]
  have hs_x : Sbtw ℝ pm10.1 c0.1 p10.1 :=
    sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun k ↦ by
        fin_cases k <;> simp [c0, p10, pm10, AffineMap.lineMap_apply_module]; norm_num⟩,
      by simp [pm10, p10, planePt_ext_iff]; norm_num⟩
  have hs_y : Sbtw ℝ p0m1.1 c0.1 p01.1 :=
    sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun k ↦ by
        fin_cases k <;> simp [c0, p01, p0m1, AffineMap.lineMap_apply_module]; norm_num⟩,
      by simp [p0m1, p01, planePt_ext_iff]; norm_num⟩
  have hcases (z : stdD11) : z = pm10 ∨ z = c0 ∨ z = p10 ∨ z = p01 ∨ z = p0m1 := by
    rcases mem_stdD11_cases z.2 with h | h | h | h | h
    exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)),
      Or.inr (Or.inr (Or.inl (Subtype.ext h))),
      Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h))))]
  have hfix_id (h : ConfigAut stdD11) (h10 : h p10 = p10) (h01 : h p01 = p01) : h = 1 := by
    have hc0_h : h c0 = c0 := Subtype.ext (stdD11_mid_eq_origin (h.sbtw_iff.mpr hs_x))
    have hpm10 : h pm10 = pm10 := by
      have hsb := h.sbtw_iff.mpr hs_x
      rw [hc0_h, h10] at hsb
      have hp := (collinear_insert_pair_iff (x := c0.1) hsb.left_ne_right).mp
        (hsb.wbtw.collinear.subset (by rintro x (rfl | rfl | rfl) <;> simp))
      rcases hcases (h pm10) with hm | hm | hm | hm | hm
      · exact hm
      · exact absurd hm (fun e ↦ hsb.left_ne (congrArg Subtype.val e))
      · exact absurd hm (fun e ↦ hsb.left_ne_right (congrArg Subtype.val e))
      · exfalso; rw [hm] at hp; simp [c0, p10, p01, perpLin_apply] at hp
      · exfalso; rw [hm] at hp; simp [c0, p10, p0m1, perpLin_apply] at hp
    have hp0m1 : h p0m1 = p0m1 := by
      have hsb := h.sbtw_iff.mpr hs_y
      rw [hc0_h, h01] at hsb
      have hp := (collinear_insert_pair_iff (x := c0.1) hsb.left_ne_right).mp
        (hsb.wbtw.collinear.subset (by rintro x (rfl | rfl | rfl) <;> simp))
      rcases hcases (h p0m1) with hm | hm | hm | hm | hm
      · exfalso; rw [hm] at hp; simp [c0, p01, pm10, perpLin_apply] at hp
      · exact absurd hm (fun e ↦ hsb.left_ne (congrArg Subtype.val e))
      · exfalso; rw [hm] at hp; simp [c0, p01, p10, perpLin_apply] at hp
      · exact absurd hm (fun e ↦ hsb.left_ne_right (congrArg Subtype.val e))
      · exact hm
    apply ConfigIso.ext; intro z; apply Subtype.ext
    simp only [configAut_one_apply]
    rcases hcases z with rfl | rfl | rfl | rfl | rfl
    exacts [congrArg Subtype.val hpm10, congrArg Subtype.val hc0_h,
      congrArg Subtype.val h10, congrArg Subtype.val h01, congrArg Subtype.val hp0m1]
  have hfc0 : f c0 = c0 := Subtype.ext (stdD11_mid_eq_origin (f.sbtw_iff.mpr hs_x))
  have hnot_col : ¬ Collinear ℝ ({c0.1, (f p10).1, (f p01).1} : Set EuclideanPlane) := by
    intro hc
    have hcol_img : Collinear ℝ (Subtype.val '' (f '' ({c0, p10, p01} : Set stdD11))) :=
      hc.subset (by
        rintro _ ⟨_, ⟨z, rfl | rfl | rfl, rfl⟩, rfl⟩
        exacts [Or.inl (congrArg Subtype.val hfc0), Or.inr (Or.inl rfl),
          Or.inr (Or.inr rfl)])
    have hcol_src : Collinear ℝ ({c0.1, p10.1, p01.1} : Set EuclideanPlane) :=
      ((f.collinear_iff {c0, p10, p01}).mp hcol_img).subset
        (by rintro _ (rfl | rfl | rfl); exacts [⟨c0, by simp⟩, ⟨p10, by simp⟩, ⟨p01, by simp⟩])
    exact not_collinear_of_det_ne_zero (by simp [c0, p10, p01]) hcol_src
  have match_g (g : DihedralGroup 4) (hg1 : diamondD11Hom g p10 = f p10)
      (hg2 : diamondD11Hom g p01 = f p01) : diamondD11Hom g = f := by
    have h1 : ((diamondD11Hom g)⁻¹ * f) p10 = p10 := by
      rw [configAut_mul_apply, ← hg1, configAut_inv_apply, ConfigIso.symm_apply_apply]
    have h2 : ((diamondD11Hom g)⁻¹ * f) p01 = p01 := by
      rw [configAut_mul_apply, ← hg2, configAut_inv_apply, ConfigIso.symm_apply_apply]
    exact inv_mul_eq_one.mp (hfix_id _ h1 h2)
  have eval_ρ (g : DihedralGroup 4) (z : stdD11) :
      (diamondD11Hom g z).1 = dihedralD11Affine g z.1 := by
    simp [diamondD11Hom]
  have eval_eq (g : DihedralGroup 4) (u v : stdD11) (hf : f u = v)
      (hd : ∀ k : Fin 2, dihedralD11Affine g u.1 k = v.1 k) : diamondD11Hom g u = f u :=
    Subtype.ext ((eval_ρ g u).trans ((PiLp.ext hd).trans (congrArg Subtype.val hf.symm)))
  rcases hcases (f p10) with h1 | h1 | h1 | h1 | h1
  · rcases hcases (f p01) with h2 | h2 | h2 | h2 | h2
    · exact absurd (EquivLike.injective f (h1.trans h2.symm)) hp10_01
    · exact absurd (EquivLike.injective f (h2.trans hfc0.symm)) hp01_c0
    · exfalso; rw [h1, h2] at hnot_col
      exact hnot_col ((collinear_insert_pair_iff (by simp [c0, pm10, planePt_ext_iff])).mpr
        (by simp [c0, pm10, p10, perpLin_apply]))
    · refine ⟨.sr 2, match_g (.sr 2) (eval_eq (.sr 2) p10 pm10 h1 fun k ↦ ?_)
        (eval_eq (.sr 2) p01 p01 h2 fun k ↦ ?_)⟩
      · fin_cases k <;>
          (dsimp [p10, pm10, dihedralD11Affine, ZMod.val, rotPow, rot90Lin, reflYLin]; simp)
      · fin_cases k <;>
          (dsimp [p01, dihedralD11Affine, ZMod.val, rotPow, rot90Lin, reflYLin]; simp)
    · refine ⟨.r 2, match_g (.r 2) (eval_eq (.r 2) p10 pm10 h1 fun k ↦ ?_)
        (eval_eq (.r 2) p01 p0m1 h2 fun k ↦ ?_)⟩
      · fin_cases k <;>
          (dsimp [p10, pm10, dihedralD11Affine, ZMod.val, rotPow, rot90Lin]; simp)
      · fin_cases k <;>
          (dsimp [p01, p0m1, dihedralD11Affine, ZMod.val, rotPow, rot90Lin]; simp)
  · exact absurd (EquivLike.injective f (h1.trans hfc0.symm)) hp10_c0
  · rcases hcases (f p01) with h2 | h2 | h2 | h2 | h2
    · exfalso; rw [h1, h2] at hnot_col
      exact hnot_col ((collinear_insert_pair_iff (by simp [c0, p10, planePt_ext_iff])).mpr
        (by simp [c0, p10, pm10, perpLin_apply]))
    · exact absurd (EquivLike.injective f (h2.trans hfc0.symm)) hp01_c0
    · exact absurd (EquivLike.injective f (h1.trans h2.symm)) hp10_01
    · refine ⟨.r 0, match_g (.r 0) (eval_eq (.r 0) p10 p10 h1 fun _ ↦ rfl)
        (eval_eq (.r 0) p01 p01 h2 fun _ ↦ rfl)⟩
    · refine ⟨.sr 0, match_g (.sr 0) (eval_eq (.sr 0) p10 p10 h1 fun k ↦ ?_)
        (eval_eq (.sr 0) p01 p0m1 h2 fun k ↦ ?_)⟩
      · fin_cases k <;> (dsimp [p10, dihedralD11Affine, ZMod.val, rotPow, reflYLin]; simp)
      · fin_cases k <;> (dsimp [p01, p0m1, dihedralD11Affine, ZMod.val, rotPow, reflYLin]; simp)
  · rcases hcases (f p01) with h2 | h2 | h2 | h2 | h2
    · refine ⟨.r 1, match_g (.r 1) (eval_eq (.r 1) p10 p01 h1 fun k ↦ ?_)
        (eval_eq (.r 1) p01 pm10 h2 fun k ↦ ?_)⟩
      · fin_cases k <;> (dsimp [p10, p01, dihedralD11Affine, ZMod.val, rotPow, rot90Lin]; simp)
      · fin_cases k <;> (dsimp [p01, pm10, dihedralD11Affine, ZMod.val, rotPow, rot90Lin]; simp)
    · exact absurd (EquivLike.injective f (h2.trans hfc0.symm)) hp01_c0
    · refine ⟨.sr 3, match_g (.sr 3) (eval_eq (.sr 3) p10 p01 h1 fun k ↦ ?_)
        (eval_eq (.sr 3) p01 p10 h2 fun k ↦ ?_)⟩
      · fin_cases k <;>
          (dsimp [p10, p01, dihedralD11Affine, ZMod.val, rotPow, rot90Lin, reflYLin]; simp)
      · fin_cases k <;>
          (dsimp [p01, p10, dihedralD11Affine, ZMod.val, rotPow, rot90Lin, reflYLin]; simp)
    · exact absurd (EquivLike.injective f (h1.trans h2.symm)) hp10_01
    · exfalso; rw [h1, h2] at hnot_col
      exact hnot_col ((collinear_insert_pair_iff (by simp [c0, p01, planePt_ext_iff])).mpr
        (by simp [c0, p01, p0m1, perpLin_apply]))
  · rcases hcases (f p01) with h2 | h2 | h2 | h2 | h2
    · refine ⟨.sr 1, match_g (.sr 1) (eval_eq (.sr 1) p10 p0m1 h1 fun k ↦ ?_)
        (eval_eq (.sr 1) p01 pm10 h2 fun k ↦ ?_)⟩
      · fin_cases k <;>
          (dsimp [p10, p0m1, dihedralD11Affine, ZMod.val, rotPow, rot90Lin, reflYLin]; simp)
      · fin_cases k <;>
          (dsimp [p01, pm10, dihedralD11Affine, ZMod.val, rotPow, rot90Lin, reflYLin]; simp)
    · exact absurd (EquivLike.injective f (h2.trans hfc0.symm)) hp01_c0
    · refine ⟨.r 3, match_g (.r 3) (eval_eq (.r 3) p10 p0m1 h1 fun k ↦ ?_)
        (eval_eq (.r 3) p01 p10 h2 fun k ↦ ?_)⟩
      · fin_cases k <;>
          (dsimp [p10, p0m1, dihedralD11Affine, ZMod.val, rotPow, rot90Lin]; simp)
      · fin_cases k <;>
          (dsimp [p01, p10, dihedralD11Affine, ZMod.val, rotPow, rot90Lin]; simp)
    · exfalso; rw [h1, h2] at hnot_col
      exact hnot_col ((collinear_insert_pair_iff (by simp [c0, p0m1, planePt_ext_iff])).mpr
        (by simp [c0, p0m1, p01, perpLin_apply]))
    · exact absurd (EquivLike.injective f (h1.trans h2.symm)) hp10_01

/-- The diamond configuration `stdD11` ($D_{1,1}$, square with center) has automorphism group
isomorphism to `DihedralGroup 4` (the dihedral group of the square, of order $8$). -/
noncomputable def diamond_one_one_aut_equiv : ConfigAut stdD11 ≃* DihedralGroup 4 :=
  (MulEquiv.ofBijective diamondD11Hom ⟨diamondD11Hom_injective, diamondD11Hom_surjective⟩).symm

/-- The automorphism group of `stdD11` ($D_{1,1}$) has cardinality $8$. -/
theorem diamond_one_one_aut_card : Nat.card (ConfigAut stdD11) = 8 := by
  rw [Nat.card_congr diamond_one_one_aut_equiv.toEquiv, DihedralGroup.nat_card]

/-- The subdiamond configuration `stdI02` ($I_{0,2}$, triangle with interior point) has
automorphism group isomorphic to `Equiv.Perm (Fin 3)` (order $6$). -/
noncomputable def subdiamond_zero_two_aut_equiv : ConfigAut stdI02 ≃* Equiv.Perm (Fin 3) := by
  let vstd : Fin 3 → EuclideanPlane := ![planePt 0 0, planePt 1 0, planePt 0 1]
  have hv_inj : Function.Injective vstd := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by simp [vstd, planePt_ext_iff])
  have hd_not : planePt (1 / 4) (1 / 4) ∉ range vstd := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [vstd, planePt_ext_iff] at hi
  have hY : stdI02 = insert (planePt (1 / 4) (1 / 4)) (range vstd) := by
    rw [stdI02_def]; ext q; simp only [mem_insert_iff, mem_singleton_iff, mem_range]
    exact ⟨by rintro (rfl | rfl | rfl | rfl);
              exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inr ⟨2, rfl⟩, Or.inl rfl],
      by rintro (rfl | ⟨i, rfl⟩); exacts [by simp, by fin_cases i <;> simp [vstd]]⟩
  have hY_mem {q : EuclideanPlane} :
      q ∈ stdI02 ↔ q = planePt (1 / 4) (1 / 4) ∨ ∃ i : Fin 3, vstd i = q := by
    rw [hY, mem_insert_iff, mem_range]
  let eOpt : Option (Fin 3) ≃ stdI02 :=
    { toFun := fun o ↦ match o with
        | none => ⟨planePt (1 / 4) (1 / 4), hY_mem.mpr (Or.inl rfl)⟩
        | some i => ⟨vstd i, hY_mem.mpr (Or.inr ⟨i, rfl⟩)⟩
      invFun := fun y ↦ by
        classical
        exact if h : y.1 = planePt (1 / 4) (1 / 4) then none
          else some ((hY_mem.mp y.2).resolve_left h).choose
      left_inv := fun o ↦ by
        classical
        cases o with
        | none => simp
        | some i =>
          have hne : vstd i ≠ planePt (1 / 4) (1 / 4) := fun h ↦ hd_not ⟨i, h⟩
          simp only [hne, ↓reduceDIte, Option.some.injEq]
          exact hv_inj ((hY_mem.mp (hY_mem.mpr (Or.inr ⟨i, rfl⟩))).resolve_left hne).choose_spec
      right_inv := fun y ↦ by
        classical
        by_cases h : y.1 = planePt (1 / 4) (1 / 4)
        · exact Subtype.ext (by simp [h])
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext ((hY_mem.mp y.2).resolve_left h).choose_spec }
  -- Characterize `rchOperator stdI02 A`: `none` added iff all `some i ∈ eOpt ⁻¹' A`
  have hrch (A : Set stdI02) (o : Option (Fin 3)) :
      eOpt o ∈ rchOperator stdI02 A ↔
        eOpt o ∈ A ∨ (o = none ∧ ∀ i : Fin 3, eOpt (some i) ∈ A) := by
    refine ⟨fun hm ↦ ?_, fun h ↦ h.elim (fun ha ↦ (rchOperator stdI02).le_closure A ha)
      fun ⟨ho, hall⟩ ↦ ?_⟩
    · by_cases hA : eOpt o ∈ A
      · exact Or.inl hA
      · right
        cases o with
        | some i =>
          exfalso
          have hi_ext : (eOpt (some i)).1 ∈ relExtremePoints stdI02 := by
            rw [relExtremePoints_stdI02]; fin_cases i <;> simp [eOpt, vstd]
          rw [mem_relExtremePoints_iff, isRelConvex_iff, rch_def] at hi_ext
          have hsub : Subtype.val '' A ⊆ stdI02 \ {(eOpt (some i)).1} :=
            fun _ ⟨q, hqA, hqv⟩ ↦ ⟨hqv ▸ q.2, fun h0 ↦ hA (Subtype.ext (hqv.trans h0) ▸ hqA)⟩
          exact (hi_ext.2.subset ⟨convexHull_mono hsub (mem_rchOperator_iff.mp hm),
            (eOpt (some i)).2⟩).2 rfl
        | none =>
          refine ⟨rfl, fun i ↦ by_contra fun hni ↦ ?_⟩
          let l0 : EuclideanPlane →ₗ[ℝ] ℝ :=
            { toFun := fun p ↦ p 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          let l1 : EuclideanPlane →ₗ[ℝ] ℝ :=
            { toFun := fun p ↦ p 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          have hl0 (p : EuclideanPlane) : l0 p = p 0 := rfl
          have hl1 (p : EuclideanPlane) : l1 p = p 1 := rfl
          let ℓ : Fin 3 → EuclideanPlane →ₗ[ℝ] ℝ := ![-(l0 + l1), l0, l1]
          let cbd : Fin 3 → ℝ := ![-1, 0, 0]
          refine notMem_convexHull_of_linear_lt (S := Subtype.val '' A) (ℓ i) (c := cbd i)
            (fun q ⟨y, hyA, hyq⟩ ↦ ?_)
            (by fin_cases i <;> simp [eOpt, ℓ, cbd, hl0, hl1]; norm_num)
            (mem_rchOperator_iff.mp hm)
          subst hyq
          obtain ⟨o', rfl⟩ := eOpt.surjective y
          cases o' with
          | none => exact absurd hyA hA
          | some j =>
            have hji : j ≠ i := fun h ↦ hni (h ▸ hyA)
            fin_cases i <;> fin_cases j <;>
              first
              | exact absurd rfl hji
              | simp [ℓ, cbd, eOpt, vstd, hl0, hl1]
    · subst ho
      rw [mem_rchOperator_iff]
      exact mem_convexHull_of_exists_fintype ![1 / 2, 1 / 4, 1 / 4] vstd
        (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
        (fun i ↦ ⟨eOpt (some i), hall i, rfl⟩)
        (PiLp.ext fun k ↦ by fin_cases k <;> simp [eOpt, vstd, Fin.sum_univ_three])
  let mkAut (σ : Equiv.Perm (Fin 3)) : ConfigAut stdI02 :=
    let eqv : stdI02 ≃ stdI02 := eOpt.symm.trans ((Equiv.optionCongr σ).trans eOpt)
    { toEquiv := eqv
      map_rchOperator' := fun A ↦ by
        ext y
        obtain ⟨o, rfl⟩ := eOpt.surjective y
        have hmem_img (u : Option (Fin 3)) :
            eOpt (Equiv.optionCongr σ u) ∈ eqv '' A ↔ eOpt u ∈ A := by
          simp only [eqv, Equiv.trans_apply, mem_image]
          refine ⟨fun ⟨x, hxA, hxy⟩ ↦ ?_, fun hu ↦ ⟨eOpt u, hu, by simp⟩⟩
          have : x = eOpt u := by
            have h1 := eOpt.injective hxy
            have h2 := (Equiv.optionCongr σ).injective
              (by simpa [eOpt.apply_symm_apply] using h1)
            exact (eOpt.apply_symm_apply x).symm.trans (congrArg eOpt h2)
          exact this ▸ hxA
        obtain ⟨o₀, rfl⟩ := (Equiv.optionCongr σ).surjective o
        simp only [mem_image]
        have lhs_iff : (∃ x ∈ rchOperator stdI02 A, eqv x = eOpt (Equiv.optionCongr σ o₀)) ↔
            eOpt o₀ ∈ rchOperator stdI02 A := by
          refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun ho₀ ↦ ⟨eOpt o₀, ho₀, by simp [eqv]⟩⟩
          have : x = eOpt o₀ := eqv.injective (hxe.trans (by simp [eqv]))
          exact this ▸ hx
        rw [lhs_iff, hrch A o₀, hrch (eqv '' A) (Equiv.optionCongr σ o₀), hmem_img o₀]
        refine or_congr Iff.rfl (and_congr ?_ ?_)
        · cases o₀ <;> simp
        · refine ⟨fun hall i ↦ ?_, fun hall i ↦ (hmem_img (some i)).mp (hall (σ i))⟩
          obtain ⟨j, rfl⟩ := σ.surjective i
          exact (hmem_img (some j)).mpr (hall j) }
  have hmkAut_apply (σ : Equiv.Perm (Fin 3)) (y : stdI02) :
      mkAut σ y = eOpt (Equiv.optionCongr σ (eOpt.symm y)) :=
    ConfigIso.mk_apply _ _ y
  let ψ : Equiv.Perm (Fin 3) →* ConfigAut stdI02 :=
    { toFun := mkAut
      map_one' := by
        apply ConfigIso.ext; intro y
        rw [hmkAut_apply, configAut_one_apply]
        obtain ⟨o, rfl⟩ := eOpt.surjective y; cases o <;> simp
      map_mul' := fun σ₁ σ₂ ↦ by
        apply ConfigIso.ext; intro y
        rw [configAut_mul_apply, hmkAut_apply, hmkAut_apply, hmkAut_apply]
        obtain ⟨o, rfl⟩ := eOpt.surjective y; cases o <;> simp }
  have hψ_inj : Function.Injective ψ := by
    intro σ₁ σ₂ h
    apply Equiv.ext; intro i
    have hi := congrArg (fun f : ConfigAut stdI02 ↦ eOpt.symm (f (eOpt (some i)))) h
    simpa [ψ, hmkAut_apply] using hi
  have hψ_surj : Function.Surjective ψ := by
    intro f
    have hf_none : f (eOpt none) = eOpt none := by
      have himg := f.image_relExtremePoints
      have hnot : (f (eOpt none)).1 ∉ relExtremePoints stdI02 := fun hm ↦ by
        rw [← himg] at hm
        obtain ⟨_, ⟨x, hx_ext, rfl⟩, hval⟩ := hm
        have hx_eq : x = eOpt none := EquivLike.injective f (Subtype.ext hval)
        rw [hx_eq, relExtremePoints_stdI02] at hx_ext
        simp [eOpt, planePt_ext_iff] at hx_ext
      obtain ⟨o, ho⟩ := eOpt.surjective (f (eOpt none))
      cases o with
      | none => exact ho.symm
      | some i =>
        exfalso; apply hnot; rw [← ho, relExtremePoints_stdI02]
        fin_cases i <;> simp [eOpt, vstd]
    let gOpt : Option (Fin 3) ≃ Option (Fin 3) := eOpt.trans (f.toEquiv.trans eOpt.symm)
    have hg_none : gOpt none = none := by simp [gOpt, ConfigIso.coe_toEquiv, hf_none]
    have hg_symm_none : gOpt.symm none = none :=
      (congrArg gOpt.symm hg_none.symm).trans (gOpt.symm_apply_apply none)
    let toF : Fin 3 → Fin 3 := fun i ↦
      match h : gOpt (some i) with
      | some j => j
      | none => False.elim ((Option.some_ne_none i) (gOpt.injective (h.trans hg_none.symm)))
    let invF : Fin 3 → Fin 3 := fun i ↦
      match h : gOpt.symm (some i) with
      | some j => j
      | none => False.elim ((Option.some_ne_none i)
          (gOpt.symm.injective (h.trans hg_symm_none.symm)))
    have htoF (i : Fin 3) : gOpt (some i) = some (toF i) := by
      dsimp only [toF]
      split
      · rename_i j h; exact h
      · rename_i h
        exact False.elim ((Option.some_ne_none i) (gOpt.injective (h.trans hg_none.symm)))
    let σ : Equiv.Perm (Fin 3) :=
      { toFun := toF
        invFun := invF
        left_inv := fun i ↦ Option.some.inj <| by
          have h1 : gOpt.symm (some (toF i)) = some i := by rw [← htoF i, gOpt.symm_apply_apply]
          dsimp only [invF]; split
          · rename_i j hj; exact (hj.symm.trans h1)
          · rename_i hj; exact absurd (hj.symm.trans h1) (by simp)
        right_inv := fun i ↦ Option.some.inj <| by
          have hinv (k : Fin 3) : gOpt.symm (some k) = some (invF k) := by
            dsimp only [invF]; split
            · rename_i j hj; exact hj
            · rename_i hj
              exact False.elim ((Option.some_ne_none k)
                (gOpt.symm.injective (hj.trans hg_symm_none.symm)))
          rw [← htoF, ← hinv i, gOpt.apply_symm_apply] }
    refine ⟨σ, ?_⟩
    apply ConfigIso.ext; intro y
    change mkAut σ y = f y
    rw [hmkAut_apply]
    obtain ⟨o, rfl⟩ := eOpt.surjective y
    cases o with
    | none => simp [hf_none]
    | some i =>
      have : eOpt (some (toF i)) = f (eOpt (some i)) := by
        rw [← htoF i]; simp [gOpt, ConfigIso.coe_toEquiv]
      simpa [σ] using this
  exact (MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

/-- The automorphism group of `stdI02` ($I_{0,2}$) has cardinality $6$. -/
theorem subdiamond_zero_two_aut_card : Nat.card (ConfigAut stdI02) = 6 := by
  rw [Nat.card_congr subdiamond_zero_two_aut_equiv.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]; rfl

end AutomorphismGroups

section FactorWordLattices

/-- The type of factor words (contiguous infixes) of `List.finRange n`, ordered by factor-word
inclusion `w₁.val <:+: w₂.val`. -/
@[ext]
structure FactorWord (n : ℕ) where
  /-- Underlying list of indices in `Fin n`. -/
  val : List (Fin n)
  /-- Proof that `val` is a contiguous infix of `List.finRange n`. -/
  isInfix : val <:+: List.finRange n

instance instPartialOrderFactorWord (n : ℕ) : PartialOrder (FactorWord n) where
  le u v := u.val <:+: v.val
  le_refl u := List.infix_refl u.val
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm u v huv hvu := FactorWord.ext <| by
    rcases huv with ⟨s₁, t₁, h1⟩
    rcases hvu with ⟨s₂, t₂, h2⟩
    have hlen1 := congrArg List.length h1
    have hlen2 := congrArg List.length h2
    simp only [List.length_append] at hlen1 hlen2
    have hs1 : s₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht1 : t₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs1 ht1
    simpa using h1

private lemma nodup_append_cons_inj {α : Type*} {L u₁ v₁ u₂ v₂ : List α} {a : α}
    (hL : L.Nodup) (h1 : u₁ ++ a :: v₁ = L) (h2 : u₂ ++ a :: v₂ = L) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  subst h1
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simp at h2; exact ⟨rfl, h2.symm⟩
    | cons b u₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
      rcases h2 with ⟨rfl, hv⟩
      simp only [List.nil_append, List.nodup_cons] at hL
      exact absurd (hv.symm ▸ List.mem_append_right u₂ List.mem_cons_self) hL.1
  | cons x u₁ ih =>
    rw [List.cons_append, List.nodup_cons] at hL
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
      rcases h2 with ⟨hax, _⟩
      subst hax
      exact absurd (List.mem_append_right u₁ List.mem_cons_self) hL.1
    | cons y u₂ =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rcases h2 with ⟨ryx, hrest⟩
      subst ryx
      obtain ⟨hu, hv⟩ := ih hL.2 hrest
      exact ⟨congrArg (y :: ·) hu, hv⟩

private lemma infix_iff_subset_of_nodup {α : Type*} {L w₁ w₂ : List α} (hL : L.Nodup)
    (hw₁ : w₁ <:+: L) (hw₂ : w₂ <:+: L) :
    w₁ <:+: w₂ ↔ ∀ x ∈ w₁, x ∈ w₂ := by
  refine ⟨fun ⟨s, t, h⟩ x hx ↦ h ▸ List.mem_append_left t (List.mem_append_right s hx),
    fun hsub ↦ ?_⟩
  cases w₁ with
  | nil => exact ⟨[], w₂, by simp⟩
  | cons a u =>
    rcases hw₁ with ⟨p₁, q₁, hpq₁⟩
    rcases hw₂ with ⟨p₂, q₂, hpq₂⟩
    obtain ⟨m₁, r₁, hm₁⟩ := List.mem_iff_append.mp (hsub a List.mem_cons_self)
    have hsplit₁ := nodup_append_cons_inj hL
      (by simpa [List.append_assoc] using hpq₁ : p₁ ++ a :: (u ++ q₁) = L)
      (by rw [hm₁] at hpq₂; simpa [List.append_assoc] using hpq₂ :
        (p₂ ++ m₁) ++ a :: (r₁ ++ q₂) = L)
    -- Also split at last element of `a :: u`
    have hex_last : ∃ init b, a :: u = init ++ [b] :=
      ⟨(a :: u).dropLast, (a :: u).getLast (List.cons_ne_nil a u),
        (List.dropLast_append_getLast (List.cons_ne_nil a u)).symm⟩
    obtain ⟨init, b, hlast⟩ := hex_last
    have hb_mem : b ∈ a :: u := hlast ▸ List.mem_append_right init List.mem_cons_self
    obtain ⟨m₂, n₂, hm₂⟩ := List.mem_iff_append.mp (hsub b hb_mem)
    have hsplit₂ := nodup_append_cons_inj hL
      (by rw [hlast] at hpq₁; simpa [List.append_assoc] using hpq₁ :
        (p₁ ++ init) ++ b :: q₁ = L)
      (by rw [hm₂] at hpq₂; simpa [List.append_assoc] using hpq₂ :
        (p₂ ++ m₂) ++ b :: (n₂ ++ q₂) = L)
    refine ⟨m₁, n₂, ?_⟩
    have hcomb : p₂ ++ (m₁ ++ (a :: u) ++ n₂) ++ q₂ = p₂ ++ w₂ ++ q₂ := by
      calc p₂ ++ (m₁ ++ (a :: u) ++ n₂) ++ q₂
          = (p₂ ++ m₁) ++ (a :: u) ++ (n₂ ++ q₂) := by simp [List.append_assoc]
        _ = p₁ ++ (a :: u) ++ q₁ := by rw [← hsplit₁.1, ← hsplit₂.2]
        _ = p₂ ++ w₂ ++ q₂ := hpq₁.trans hpq₂.symm
    exact List.append_cancel_left (List.append_cancel_right hcomb)

private lemma sublist_eq_of_pairwise_lt {α : Type*} [Preorder α] {L u v : List α}
    (hL : L.Pairwise (· < ·)) (hu : List.Sublist u L) (hv : List.Sublist v L)
    (hext : ∀ x, x ∈ u ↔ x ∈ v) :
    u = v := by
  induction L generalizing u v with
  | nil => rw [List.sublist_nil.mp hu, List.sublist_nil.mp hv]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hL
    have hx_not : x ∉ xs := fun hm ↦ lt_irrefl x (hL.1 x hm)
    rcases List.sublist_cons_iff.mp hu with hu_xs | ⟨u', rfl, hu'⟩ <;>
      rcases List.sublist_cons_iff.mp hv with hv_xs | ⟨v', rfl, hv'⟩
    · exact ih hL.2 hu_xs hv_xs hext
    · exact absurd ((hext x).mpr List.mem_cons_self |> hu_xs.subset) hx_not
    · exact absurd ((hext x).mp List.mem_cons_self |> hv_xs.subset) hx_not
    · congr 1
      refine ih hL.2 hu' hv' fun y ↦ ?_
      by_cases hyx : y = x
      · subst hyx
        exact iff_of_false (fun hm ↦ hx_not (hu'.subset hm)) (fun hm ↦ hx_not (hv'.subset hm))
      · simpa [List.mem_cons, hyx] using hext y

private lemma filter_finRange_isInfix {n : ℕ} (P : Fin n → Bool)
    (hconv : ∀ i j k : Fin n, P i → P j → i ≤ k → k ≤ j → P k) :
    (List.finRange n).filter P <:+: List.finRange n := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ P i = true
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · have hnil : (List.finRange n).filter P = [] :=
      List.filter_eq_nil_iff.mpr fun i _ hp ↦
        Finset.notMem_empty i (hS0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
    rw [hnil]; exact ⟨[], List.finRange n, by simp⟩
  · let a := S.min' hSne
    let b := S.max' hSne
    have haP : P a = true := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    have hbP : P b = true := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hP_iff (k : Fin n) : P k = true ↔ a ≤ k ∧ k ≤ b :=
      ⟨fun hk ↦ ⟨S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩),
          S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩,
        fun ⟨hak, hkb⟩ ↦ hconv a b k haP hbP hak hkb⟩
    let slice := ((List.finRange n).drop a.1).take (b.1 - a.1 + 1)
    have hslice_infix : slice <:+: List.finRange n :=
      ⟨(List.finRange n).take a.1, ((List.finRange n).drop a.1).drop (b.1 - a.1 + 1),
        by simp only [slice, List.append_assoc, List.take_append_drop]⟩
    have hpair : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_finRange, Fin.lt_def, Fin.val_cast]
      exact hij
    have heq : (List.finRange n).filter P = slice := by
      refine sublist_eq_of_pairwise_lt hpair List.filter_sublist
        ((List.take_sublist _ _).trans (List.drop_sublist _ _)) fun k ↦ ?_
      rw [List.mem_filter]
      simp only [List.mem_finRange, true_and, hP_iff, slice]
      rw [List.mem_iff_getElem]
      simp only [List.length_take, List.length_drop, List.length_finRange,
        List.getElem_take, List.getElem_drop, List.getElem_finRange]
      have hab : a.1 ≤ b.1 := Fin.le_def.mp (S.min'_le b (S.max'_mem hSne))
      constructor
      · rintro ⟨hak, hkb⟩
        refine ⟨k.1 - a.1, ?_, Fin.ext (by simp; omega)⟩
        have hk_lt : k.1 < n := k.2
        have h1 : a.1 ≤ k.1 := Fin.le_def.mp hak
        have h2 : k.1 ≤ b.1 := Fin.le_def.mp hkb
        omega
      · rintro ⟨m, hm, hmk⟩
        have hmk' : a.1 + m = k.1 := by simpa [Fin.ext_iff] using hmk
        have hlt_min : m < b.1 - a.1 + 1 ∧ m < n - a.1 := Nat.lt_min.mp hm
        exact ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
    rwa [heq]

/-- Order isomorphism between `RchLattice (stdLinear n)` and `FactorWord n`. -/
noncomputable def rchLatticeStdLinearOrderIsoFactorWord (n : ℕ) :
    RchLattice (stdLinear n) ≃o FactorWord n := by
  classical
  let pt (i : Fin n) : stdLinear n := ⟨planePt (i : ℝ) 0, mem_stdLinear_iff.mpr ⟨i, rfl⟩⟩
  have hpt_inj : Function.Injective pt := fun i j hij ↦ by
    have h0 := congrArg (fun u : stdLinear n ↦ u.1 0) hij
    simp only [pt, planePt_apply_zero, Nat.cast_inj] at h0
    exact Fin.ext h0
  have hpt_surj : Function.Surjective pt := fun ⟨y, hy⟩ ↦ by
    obtain ⟨i, rfl⟩ := mem_stdLinear_iff.mp hy; exact ⟨i, rfl⟩
  let toF (A : RchLattice (stdLinear n)) : FactorWord n :=
    ⟨(List.finRange n).filter (fun i ↦ decide (pt i ∈ (A : Set (stdLinear n)))),
      filter_finRange_isInfix _ fun i j k hi hj hik hkj ↦ by
        simp only [decide_eq_true_eq] at hi hj ⊢
        have hcl : rchOperator (stdLinear n) (A : Set (stdLinear n)) = A :=
          (rchOperator (stdLinear n)).isClosed_iff.mp A.2
        rw [← hcl, mem_rchOperator_iff]
        have hw : Wbtw ℝ (pt i).1 (pt k).1 (pt j).1 := by
          have hv : planePt 1 0 ≠ 0 := by intro h; have := congrArg (· 0) h; simp at this
          have heq (m : Fin n) : (pt m).1 = planePt 0 0 + (m : ℝ) • planePt 1 0 :=
            PiLp.ext fun r ↦ by fin_cases r <;> simp [pt]
          rw [heq i, heq k, heq j, wbtw_strictMono_line_iff hv (fun _ _ h ↦ Nat.cast_lt.mpr h)]
          exact Or.inl ⟨hik, hkj⟩
        let S_val := Subtype.val '' (A : Set (stdLinear n))
        exact (convex_convexHull ℝ S_val).segment_subset
          (subset_convexHull ℝ S_val ⟨pt i, hi, rfl⟩)
          (subset_convexHull ℝ S_val ⟨pt j, hj, rfl⟩) hw.mem_segment⟩
  have hinv_closed (w : FactorWord n) :
      rchOperator (stdLinear n) {x : stdLinear n | ∃ i ∈ w.val, x = pt i} =
        {x : stdLinear n | ∃ i ∈ w.val, x = pt i} :=
    Subset.antisymm (fun x hx ↦ by
      obtain ⟨k, rfl⟩ := hpt_surj x
      rw [mem_rchOperator_iff] at hx
      have hchain : IsStrictCollinearChain (fun m : Fin n ↦ planePt (m : ℝ) 0) :=
        by simpa using isStrictCollinearChain_stdAxis n 0
      have hsub : Subtype.val '' {y : stdLinear n | ∃ i ∈ w.val, y = pt i} ⊆
          range (fun m : Fin n ↦ planePt (m : ℝ) 0) :=
        fun _ ⟨y, _, hy⟩ ↦ hy ▸ mem_stdLinear_iff.mp y.2 |> fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩
      obtain ⟨_, ⟨u, ⟨i, hiw, rfl⟩, rfl⟩, _, ⟨v, ⟨j, hjw, rfl⟩, rfl⟩, hwbtw⟩ :=
        (mem_convexHull_chain_iff_exists_wbtw hchain hsub).mp hx
      have hv : planePt 1 0 ≠ 0 := by intro h; have := congrArg (· 0) h; simp at this
      have heq (m : Fin n) : (pt m).1 = planePt 0 0 + (m : ℝ) • planePt 1 0 :=
        PiLp.ext fun r ↦ by fin_cases r <;> simp [pt]
      rw [heq i, heq k, heq j,
        wbtw_strictMono_line_iff hv (fun _ _ h ↦ Nat.cast_lt.mpr h)] at hwbtw
      have hk_mem : k ∈ w.val := by
        rcases w.isInfix with ⟨s, t, hst⟩
        have in_mid {a b : Fin n} (ha : a ∈ w.val) (hb : b ∈ w.val)
            (hak : a ≤ k) (hkb : k ≤ b) : k ∈ w.val := by
          rw [List.mem_iff_getElem] at ha hb ⊢
          obtain ⟨ia, hia, rfl⟩ := ha
          obtain ⟨ib, hib, rfl⟩ := hb
          have hget_a : (s ++ w.val ++ t)[s.length + ia]'(by simp; omega) = w.val[ia] := by
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          have hget_b : (s ++ w.val ++ t)[s.length + ib]'(by simp; omega) = w.val[ib] := by
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          have hval_a : (w.val[ia]).1 = s.length + ia := by
            have := congrArg Fin.val hget_a.symm
            simpa [hst] using this
          have hval_b : (w.val[ib]).1 = s.length + ib := by
            have := congrArg Fin.val hget_b.symm
            simpa [hst] using this
          have h1 : s.length + ia ≤ k.1 := hval_a ▸ Fin.le_def.mp hak
          have h2 : k.1 ≤ s.length + ib := hval_b ▸ Fin.le_def.mp hkb
          refine ⟨k.1 - s.length, by omega, ?_⟩
          have hget_k :
              (s ++ w.val ++ t)[s.length + (k.1 - s.length)]'(by simp; omega) =
                w.val[k.1 - s.length]'(by omega) := by
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          rw [← hget_k]
          simp only [hst, List.getElem_finRange]
          exact Fin.ext (by dsimp; omega)
        rcases hwbtw with ⟨hik, hkj⟩ | ⟨hkj, hji⟩
        exacts [in_mid hiw hjw hik hkj, in_mid hjw hiw hkj hji]
      exact ⟨k, hk_mem, rfl⟩)
      ((rchOperator (stdLinear n)).le_closure _)
  let invF (w : FactorWord n) : RchLattice (stdLinear n) :=
    ⟨{x : stdLinear n | ∃ i ∈ w.val, x = pt i},
      (rchOperator (stdLinear n)).isClosed_iff.mpr (hinv_closed w)⟩
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun A ↦ SetLike.ext fun x ↦ by
        obtain ⟨k, rfl⟩ := hpt_surj x
        simp only [invF, toF, SetLike.mem_coe, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun ⟨i, hi, hik⟩ ↦ hpt_inj hik ▸ hi, fun hk ↦ ⟨k, hk, rfl⟩⟩
      right_inv := fun w ↦ by
        have h1 := (toF (invF w)).isInfix
        have h2 := w.isInfix
        have hsub1 : toF (invF w) ≤ w :=
          (infix_iff_subset_of_nodup (List.nodup_finRange n) h1 h2).mpr fun k hk ↦ by
            simp only [toF, invF, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, SetLike.mem_coe] at hk
            obtain ⟨i, hi, hik⟩ := hk
            exact hpt_inj hik ▸ hi
        have hsub2 : w ≤ toF (invF w) :=
          (infix_iff_subset_of_nodup (List.nodup_finRange n) h2 h1).mpr fun k hk ↦ by
            simp only [toF, invF, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, SetLike.mem_coe]
            exact ⟨k, hk, rfl⟩
        exact le_antisymm hsub1 hsub2
      map_rel_iff' := fun {A₁ A₂} ↦ by
        change (toF A₁).val <:+: (toF A₂).val ↔ A₁ ≤ A₂
        rw [infix_iff_subset_of_nodup (List.nodup_finRange n) (toF A₁).isInfix (toF A₂).isInfix]
        simp only [toF, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun h x hx ↦ by obtain ⟨i, rfl⟩ := hpt_surj x; exact h i hx,
          fun h i hi ↦ h hi⟩ }

noncomputable instance instLatticeFactorWord (n : ℕ) : Lattice (FactorWord n) where
  sup u v := rchLatticeStdLinearOrderIsoFactorWord n
    ((rchLatticeStdLinearOrderIsoFactorWord n).symm u ⊔
      (rchLatticeStdLinearOrderIsoFactorWord n).symm v)
  le_sup_left u v := by
    rw [← (rchLatticeStdLinearOrderIsoFactorWord n).symm.le_iff_le, OrderIso.symm_apply_apply]
    exact le_sup_left
  le_sup_right u v := by
    rw [← (rchLatticeStdLinearOrderIsoFactorWord n).symm.le_iff_le, OrderIso.symm_apply_apply]
    exact le_sup_right
  sup_le u v w hu hv := by
    rw [← (rchLatticeStdLinearOrderIsoFactorWord n).symm.le_iff_le] at hu hv ⊢
    rw [OrderIso.symm_apply_apply]
    exact sup_le hu hv
  inf u v := rchLatticeStdLinearOrderIsoFactorWord n
    ((rchLatticeStdLinearOrderIsoFactorWord n).symm u ⊓
      (rchLatticeStdLinearOrderIsoFactorWord n).symm v)
  inf_le_left u v := by
    rw [← (rchLatticeStdLinearOrderIsoFactorWord n).symm.le_iff_le, OrderIso.symm_apply_apply]
    exact inf_le_left
  inf_le_right u v := by
    rw [← (rchLatticeStdLinearOrderIsoFactorWord n).symm.le_iff_le, OrderIso.symm_apply_apply]
    exact inf_le_right
  le_inf u v w hu hv := by
    rw [← (rchLatticeStdLinearOrderIsoFactorWord n).symm.le_iff_le] at hu hv ⊢
    rw [OrderIso.symm_apply_apply]
    exact le_inf hu hv

private lemma stdLinear_isCompleteConfig_all (n : ℕ) : IsCompleteConfig (stdLinear n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : stdLinear 0 = ∅ := by ext x; simp
    rw [hemp, isCompleteConfig_iff]
    refine Subset.antisymm (fun x hx ↦ ?_) (subset_configCompletion ∅)
    rw [mem_configCompletion_iff, chLattice_def] at hx
    let L₀ : Sublattice (ConvexLattice EuclideanPlane) :=
      { carrier := {⊥}
        supClosed' := fun _ ha _ hb ↦ by rw [mem_singleton_iff] at ha hb ⊢; subst ha hb; simp
        infClosed' := fun _ ha _ hb ↦ by rw [mem_singleton_iff] at ha hb ⊢; subst ha hb; simp }
    have hmem : singletonConvex x ∈ L₀ :=
      (Sublattice.mem_sInf.mp hx) L₀ ⟨rfl, fun _ h ↦ False.elim h⟩
    have hbot : singletonConvex x = ⊥ := hmem
    have : x ∈ ((⊥ : ConvexLattice EuclideanPlane) : Set EuclideanPlane) := by
      rw [← hbot, coe_singletonConvex]; exact mem_singleton x
    simp at this
  · exact (isLinearConfig_stdLinear hn).isCompleteConfig

/-- Order isomorphism $\mathscr{K}^2(\mathrm{stdLinear}\ n) \cong \mathcal{W}_n$. -/
noncomputable def stdLinear_chLattice_orderIso (n : ℕ) :
    chLattice (stdLinear n) ≃o FactorWord n :=
  (chLatticeOrderIsoRchLattice (stdLinear_finite n) (stdLinear_isCompleteConfig_all n)).trans
    (rchLatticeStdLinearOrderIsoFactorWord n)

/-- For every linear configuration $L_n$, its convex hull lattice $\mathscr{K}^2(X)$ is
isomorphic to the factor-word lattice $\mathcal{W}_n$. -/
theorem linearConfig_chLattice_orderIso {n : ℕ} {X : Set EuclideanPlane}
    (hX : IsLinearConfig n X) : Nonempty (chLattice X ≃o FactorWord n) := by
  have hn : 0 < n := by rw [isLinearConfig_iff] at hX; exact hX.1
  obtain ⟨e⟩ := (configEquiv_iff_chLattice_orderIso hX.isCompleteConfig
    (isLinearConfig_stdLinear hn).isCompleteConfig).mp hX.configEquiv_stdLinear
  exact ⟨e.trans (stdLinear_chLattice_orderIso n)⟩

/-- Order isomorphism between `RchLattice (stdTriangular n)` and
`Bool × RchLattice (stdLinear n)`. -/
noncomputable def rchLatticeStdTriangularOrderIso (n : ℕ) :
    RchLattice (stdTriangular n) ≃o Bool × RchLattice (stdLinear n) := by
  classical
  let sPt : stdTriangular n := ⟨planePt 0 1, mem_stdTriangular_iff.mpr (Or.inl rfl)⟩
  let incl : stdLinear n → stdTriangular n := fun x ↦
    ⟨x.1, stdTriangular_def n ▸ Or.inr x.2⟩
  have hincl_inj : Function.Injective incl := fun x₁ x₂ h ↦
    Subtype.ext (congrArg (Subtype.val : stdTriangular n → EuclideanPlane) h)
  have hs_not : planePt 0 1 ∉ stdLinear n := by
    rw [mem_stdLinear_iff]; rintro ⟨k, hk⟩
    have := congrArg (· 1) hk; simp at this
  have hincl_ne (x : stdLinear n) : incl x ≠ sPt := fun h ↦ by
    have hv : x.1 = planePt 0 1 := congrArg Subtype.val h
    exact hs_not (hv ▸ x.2)
  have htoF_closed (A : RchLattice (stdTriangular n)) :
      rchOperator (stdLinear n) (incl ⁻¹' (A : Set (stdTriangular n))) =
        incl ⁻¹' (A : Set (stdTriangular n)) :=
    Subset.antisymm (fun x hx ↦ by
      have hxT : incl x ∈ rchOperator (stdTriangular n) (A : Set (stdTriangular n)) := by
        rw [mem_rchOperator_iff] at hx ⊢
        exact convexHull_mono
          (fun _ hq ↦ by obtain ⟨y, hy, rfl⟩ := hq; exact ⟨incl y, hy, rfl⟩) hx
      have hcl : rchOperator (stdTriangular n) (A : Set (stdTriangular n)) = A :=
        (rchOperator (stdTriangular n)).isClosed_iff.mp A.2
      rwa [hcl] at hxT) ((rchOperator (stdLinear n)).le_closure _)
  let toF (A : RchLattice (stdTriangular n)) : Bool × RchLattice (stdLinear n) :=
    (decide (sPt ∈ (A : Set (stdTriangular n))),
      ⟨incl ⁻¹' (A : Set (stdTriangular n)),
        (rchOperator (stdLinear n)).isClosed_iff.mpr (htoF_closed A)⟩)
  let eval1 : EuclideanPlane →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heval1 (u : EuclideanPlane) : eval1 u = u 1 := rfl
  have hinvF_closed (p : Bool × RchLattice (stdLinear n)) :
      rchOperator (stdTriangular n)
        {y : stdTriangular n |
          (p.1 = true ∧ y = sPt) ∨ ∃ x ∈ (p.2 : Set (stdLinear n)), y = incl x} =
        {y : stdTriangular n |
          (p.1 = true ∧ y = sPt) ∨ ∃ x ∈ (p.2 : Set (stdLinear n)), y = incl x} :=
    Subset.antisymm (fun y hy ↦ by
      let U : Set (stdTriangular n) :=
        {y : stdTriangular n |
          (p.1 = true ∧ y = sPt) ∨ ∃ x ∈ (p.2 : Set (stdLinear n)), y = incl x}
      rw [mem_rchOperator_iff] at hy
      rcases mem_stdTriangular_iff.mp y.2 with hy_s | ⟨k, hy_k⟩
      · have hys : y = sPt := Subtype.ext hy_s
        subst hys
        by_cases hb : p.1 = true
        · exact Or.inl ⟨hb, rfl⟩
        · exfalso
          refine notMem_convexHull_of_linear_lt (S := Subtype.val '' U) eval1
            (c := 0) (fun q ⟨z, hz, hzq⟩ ↦ ?_) (by simp [heval1, sPt]) hy
          subst hzq
          rcases hz with ⟨hb', _⟩ | ⟨x, _, rfl⟩
          · exact absurd hb' hb
          · obtain ⟨j, hj⟩ := mem_stdLinear_iff.mp x.2
            simp [heval1, incl, hj]
      · let x₀ : stdLinear n := ⟨y.1, mem_stdLinear_iff.mpr ⟨k, hy_k⟩⟩
        refine Or.inr ⟨x₀, ?_, rfl⟩
        have hx_hull : x₀.1 ∈ convexHull ℝ (Subtype.val '' (p.2 : Set (stdLinear n))) := by
          let pts : Fin (n + 1) → EuclideanPlane :=
            Fin.cases (planePt 0 1) (fun i ↦ planePt (i : ℝ) 0)
          obtain ⟨w, hw0, hwout, hwsum, hwcomb⟩ := exists_weights_fin (S := Subtype.val '' U) pts
            (fun q ⟨z, hz, hzq⟩ ↦ by
              subst hzq
              rcases hz with ⟨_, rfl⟩ | ⟨x, _, rfl⟩
              · exact ⟨0, rfl⟩
              · obtain ⟨i, hi⟩ := mem_stdLinear_iff.mp x.2
                exact ⟨i.succ, hi.symm⟩) hy
          rw [Fin.sum_univ_succ] at hwsum hwcomb
          have hy1 : w 0 = 0 := by
            simpa [heval1, pts, hy_k] using congrArg eval1 hwcomb
          let S_pos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < w i.succ
          exact mem_convexHull_of_exists_fintype (ι := S_pos)
            (fun j ↦ w j.1.succ) (fun j ↦ planePt (j.1 : ℝ) 0)
            (fun j ↦ (Finset.mem_filter.mp j.2).2.le)
            (by
              rw [Finset.sum_coe_sort S_pos (fun i ↦ w i.succ),
                Finset.sum_filter_of_ne fun i _ h0 ↦
                  lt_of_le_of_ne (hw0 i.succ) h0.symm]
              linarith)
            (fun j ↦ by
              by_contra hnj
              refine (Finset.mem_filter.mp j.2).2.ne'
                (hwout j.1.succ fun ⟨z, hz, hzq⟩ ↦ hnj ?_)
              rcases hz with ⟨_, rfl⟩ | ⟨x, hx2, rfl⟩
              · have := congrArg (· 1) hzq; simp [sPt, pts] at this
              · exact ⟨x, hx2, hzq⟩)
            (by
              rw [Finset.sum_coe_sort S_pos (fun i ↦ w i.succ • planePt (i : ℝ) 0),
                Finset.sum_filter_of_ne fun i _ h0 ↦
                  lt_of_le_of_ne (hw0 i.succ) fun h ↦ h0 (by simp [← h]),
                ← hwcomb, hy1, zero_smul, zero_add]
              rfl)
        have hx_rch : x₀ ∈ rchOperator (stdLinear n) (p.2 : Set (stdLinear n)) :=
          mem_rchOperator_iff.mpr hx_hull
        have hcl : rchOperator (stdLinear n) (p.2 : Set (stdLinear n)) = p.2 :=
          (rchOperator (stdLinear n)).isClosed_iff.mp p.2.2
        rwa [hcl] at hx_rch) ((rchOperator (stdTriangular n)).le_closure _)
  let invF (p : Bool × RchLattice (stdLinear n)) : RchLattice (stdTriangular n) :=
    ⟨{y : stdTriangular n |
        (p.1 = true ∧ y = sPt) ∨ ∃ x ∈ (p.2 : Set (stdLinear n)), y = incl x},
      (rchOperator (stdTriangular n)).isClosed_iff.mpr (hinvF_closed p)⟩
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun A ↦ SetLike.ext fun y ↦ by
        simp only [invF, toF, SetLike.mem_coe, decide_eq_true_eq]
        rcases mem_stdTriangular_iff.mp y.2 with hys | ⟨k, hyk⟩
        · have hy_eq : y = sPt := Subtype.ext hys
          subst hy_eq
          exact ⟨fun h ↦ h.elim (·.1) (fun ⟨x, _, hx⟩ ↦ absurd hx.symm (hincl_ne x)),
            fun h ↦ Or.inl ⟨h, rfl⟩⟩
        · let x : stdLinear n := ⟨y.1, mem_stdLinear_iff.mpr ⟨k, hyk⟩⟩
          have hy_incl : y = incl x := rfl
          rw [hy_incl]
          exact ⟨fun h ↦ h.elim (fun ⟨_, hs⟩ ↦ absurd hs (hincl_ne x))
              (fun ⟨x', hx', hxx⟩ ↦ hincl_inj hxx ▸ hx'),
            fun hy ↦ Or.inr ⟨x, hy, rfl⟩⟩
      right_inv := fun ⟨b, B⟩ ↦ Prod.ext
        (by
          simp only [toF, invF, SetLike.mem_coe]
          cases b
          · simp only [Bool.false_eq_true, false_and, false_or, decide_eq_false_iff_not]
            rintro ⟨x, _, hx⟩; exact hincl_ne x hx.symm
          · exact decide_eq_true_eq.mpr (Or.inl ⟨rfl, rfl⟩))
        (SetLike.ext fun x ↦ by
          simp only [toF, invF, SetLike.mem_coe]
          exact ⟨fun h ↦ h.elim (fun ⟨_, hs⟩ ↦ absurd hs (hincl_ne x))
              (fun ⟨x', hx', hxx⟩ ↦ hincl_inj hxx ▸ hx'),
            fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩)
      map_rel_iff' := fun {A₁ A₂} ↦ by
        have hdec {P Q : Prop} [Decidable P] [Decidable Q] :
            (decide P ≤ decide Q) ↔ (P → Q) := by
          by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
        change (decide (sPt ∈ (A₁ : Set _)) ≤ decide (sPt ∈ (A₂ : Set _))) ∧
            (∀ x : stdLinear n, incl x ∈ (A₁ : Set _) → incl x ∈ (A₂ : Set _)) ↔
          A₁ ≤ A₂
        rw [hdec]
        constructor
        · rintro ⟨hs_imp, hax⟩ y hy
          rcases mem_stdTriangular_iff.mp y.2 with hys | ⟨k, hyk⟩
          · have hy_eq : y = sPt := Subtype.ext hys
            rw [hy_eq] at hy ⊢; exact hs_imp hy
          · exact hax ⟨y.1, mem_stdLinear_iff.mpr ⟨k, hyk⟩⟩ hy
        · intro hle
          exact ⟨fun hs ↦ hle hs, fun x hx ↦ hle hx⟩ }

/-- For $n > 1$, the convex hull lattice $\mathscr{K}^2(\mathrm{stdTriangular}\ n)$ is isomorphic
to $\mathcal{C}_2 \times \mathcal{W}_n$ (`Bool × FactorWord n`). -/
noncomputable def stdTriangular_chLattice_orderIso {n : ℕ} (hn : 1 < n) :
    chLattice (stdTriangular n) ≃o Bool × FactorWord n :=
  let prodIso : Bool × RchLattice (stdLinear n) ≃o Bool × FactorWord n :=
    { toEquiv := Equiv.prodCongr (Equiv.refl Bool) (rchLatticeStdLinearOrderIsoFactorWord n).toEquiv
      map_rel_iff' := by simp [Prod.le_def] }
  (chLatticeOrderIsoRchLattice (stdTriangular_finite n)
    (isTriangularConfig_stdTriangular hn).isCompleteConfig).trans
    ((rchLatticeStdTriangularOrderIso n).trans prodIso)

/-- For every triangular configuration $T_n$ ($n > 1$), its convex hull lattice $\mathscr{K}^2(X)$
is isomorphic to $\mathcal{C}_2 \times \mathcal{W}_n$ (`Bool × FactorWord n`). -/
theorem triangularConfig_chLattice_orderIso {n : ℕ} {X : Set EuclideanPlane}
    (hX : IsTriangularConfig n X) : Nonempty (chLattice X ≃o Bool × FactorWord n) := by
  have hn : 1 < n := by rw [isTriangularConfig_iff] at hX; exact hX.1
  obtain ⟨e⟩ := (configEquiv_iff_chLattice_orderIso hX.isCompleteConfig
    (isTriangularConfig_stdTriangular hn).isCompleteConfig).mp hX.configEquiv_stdTriangular
  exact ⟨e.trans (stdTriangular_chLattice_orderIso hn)⟩

end FactorWordLattices

end Papers.arxiv_2407_17210
