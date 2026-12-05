module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Globalization of Partial Actions of Ordered Groupoids on Rings",
   arXiv:2402.16758, https://arxiv.org/abs/2402.16758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16758.CanonicalGlobalization

/-!
# Canonical Globalization Ideal Structure

Proves the ideal property $\varphi_e(A_e) \triangleleft B_e$, product closure
$B_{g_1} B_{g_2} \subseteq B_{g_1} \cap B_{g_2}$, and additive-sum generation
$B_g = \sum_{r(h) \le r(g)} \gamma_h(\varphi_{d(h)}(A_{d(h)}))$ for the canonical globalization
construction of Theorem 3.6 of Lautenschlaeger and Tamusiunas
(`arXiv:2402.16758`).

## Main declarations
- `Papers.arxiv_2402_16758.canonGen_mul_canonEmb`,
  `Papers.arxiv_2402_16758.canonEmb_mul_canonGen`,
  `Papers.arxiv_2402_16758.canonEmb_ideal`: two-sided ideal property $\varphi_e(A_e) \triangleleft
  B_e$.
- `Papers.arxiv_2402_16758.canonCarrier_mul_mem_both`: product closure across carrier subrings.
- `Papers.arxiv_2402_16758.canonCarrier_toAddSubgroup_eq`: additive-sum generation of $B_g$.

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Section 3, Theorem 3.6 (`\label{teoglob}`, lines 291–376): `canonGen_mul_canonEmb`,
    `canonEmb_mul_canonGen`, `canonEmb_ideal`, `canonCarrier_mul_mem_both`,
    `canonCarrier_toAddSubgroup_eq`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u v

section CanonicalIdeal

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
  (hOG : 𝒢.IsOrderedGroupoid) {A : Type v} [NonUnitalRing A]
  (α : PartialOrderedAction 𝒢 A) (hα : α.IsUnital)

private lemma actVal_congr_left (α : PartialOrderedAction 𝒢 A)
    {g₁ g₂ : G} (hg : g₁ = g₂) {a : A}
    (h₁ : a ∈ α.carrier (𝒢.inv g₁)) (h₂ : a ∈ α.carrier (𝒢.inv g₂)) :
    α.actVal g₁ a h₁ = α.actVal g₂ a h₂ := by
  subst hg; rfl

private lemma comp_inv_mul_eq {G : Type u} {𝒢 : PartialGroupoid G} {h k : G}
    (hreq : 𝒢.ran h = 𝒢.ran k) (hhk : 𝒢.Comp (𝒢.inv h) k) :
    let hcomp : 𝒢.Comp h (𝒢.mul (𝒢.inv h) k hhk) :=
      𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.ran_mul hhk).trans (𝒢.ran_inv h)).symm
    𝒢.mul h (𝒢.mul (𝒢.inv h) k hhk) hcomp = k := by
  intro hcomp
  have hhh : 𝒢.Comp h (𝒢.inv h) := 𝒢.comp_iff_dom_eq_ran.mpr (𝒢.ran_inv h).symm
  have hrk' : 𝒢.Comp (𝒢.ran h) k :=
    𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_ran h).trans hreq)
  have hcongr : 𝒢.mul (𝒢.mul h (𝒢.inv h) hhh) k (𝒢.comp_mul_left hhh hhk) =
      𝒢.mul (𝒢.ran h) k hrk' := by
    congr 1; exact 𝒢.mul_self_inv h hhh
  have hk_ran : 𝒢.Comp (𝒢.ran k) k := 𝒢.comp_ran k
  have hcongr2 : 𝒢.mul (𝒢.ran h) k hrk' = 𝒢.mul (𝒢.ran k) k hk_ran := by
    congr 1
  exact (𝒢.mul_assoc hhh hhk).trans (hcongr.trans (hcongr2.trans (𝒢.mul_ran k hk_ran)))

private lemma comp_mul_inv_eq {G : Type u} {𝒢 : PartialGroupoid G} {h k : G}
    (hreq : 𝒢.ran h = 𝒢.ran k) (hkh : 𝒢.Comp (𝒢.inv k) h) :
    let hcomp : 𝒢.Comp (𝒢.mul (𝒢.inv k) h hkh) (𝒢.inv h) :=
      𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_mul hkh).trans (𝒢.ran_inv h).symm)
    𝒢.mul (𝒢.mul (𝒢.inv k) h hkh) (𝒢.inv h) hcomp = 𝒢.inv k := by
  intro hcomp
  have hhh : 𝒢.Comp h (𝒢.inv h) := 𝒢.comp_iff_dom_eq_ran.mpr (𝒢.ran_inv h).symm
  have hrk' : 𝒢.Comp (𝒢.inv k) (𝒢.ran h) :=
    𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv k).trans (hreq.symm.trans (𝒢.ran_ran h).symm))
  have hcongr : 𝒢.mul (𝒢.inv k) (𝒢.mul h (𝒢.inv h) hhh) (𝒢.comp_mul_right hkh hhh) =
      𝒢.mul (𝒢.inv k) (𝒢.ran h) hrk' := by
    congr 1; exact 𝒢.mul_self_inv h hhh
  have hk_dom : 𝒢.Comp (𝒢.inv k) (𝒢.dom (𝒢.inv k)) := 𝒢.comp_dom (𝒢.inv k)
  have hcongr2 : 𝒢.mul (𝒢.inv k) (𝒢.ran h) hrk' = 𝒢.mul (𝒢.inv k) (𝒢.dom (𝒢.inv k)) hk_dom := by
    have hdom_eq : 𝒢.ran h = 𝒢.dom (𝒢.inv k) := hreq.trans (𝒢.dom_inv k).symm
    generalize hy : 𝒢.dom (𝒢.inv k) = y at hdom_eq hk_dom
    subst hdom_eq
    congr 1
  exact (𝒢.mul_assoc hkh hhh).symm.trans (hcongr.trans (hcongr2.trans (𝒢.mul_dom (𝒢.inv k) hk_dom)))

private lemma canonGen_eval_mul_unit_eq {h k : G} (hreq : 𝒢.ran h = 𝒢.ran k)
    (d : α.carrier (𝒢.dom h)) :
    let hhk : 𝒢.Comp (𝒢.inv h) k :=
      𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv h).trans hreq)
    let u := α.actVal h (d.1 * α.unit hα (𝒢.inv h))
      (mul_unit_mem_carrier_self α hα d.1 (𝒢.inv h))
    α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
        (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) *
        α.unit hα (𝒢.inv k) =
      α.actVal (𝒢.inv k) (u * α.unit hα k)
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα u k) := by
  intro hhk u
  have hcomp_kh : 𝒢.Comp (𝒢.inv k) h :=
    𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv k).trans hreq.symm)
  have hinv_eq : 𝒢.inv (𝒢.mul (𝒢.inv h) k hhk) = 𝒢.mul (𝒢.inv k) h hcomp_kh := by
    rw [𝒢.inv_mul hhk]; congr 1; exact 𝒢.inv_inv h
  set m := 𝒢.mul (𝒢.inv k) h hcomp_kh
  have hm_inv : 𝒢.inv m = 𝒢.mul (𝒢.inv h) k hhk := by
    simp only [m, 𝒢.inv_mul hcomp_kh, 𝒢.inv_inv]
  have hm_hinv : 𝒢.Comp m (𝒢.inv h) :=
    𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_mul hcomp_kh).trans (𝒢.ran_inv h).symm)
  have hm_prod : 𝒢.mul m (𝒢.inv h) hm_hinv = 𝒢.inv k := comp_mul_inv_eq hreq hcomp_kh
  have hunit_m := α.actVal_unit_mul_unit hα hm_hinv
  rw [hm_prod] at hunit_m
  have hdm_mem : d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk) ∈ α.carrier (𝒢.inv m) := by
    rw [hm_inv]; exact mul_unit_mem_carrier_self α hα d.1 _
  have hm_act_mem : α.actVal m (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hdm_mem ∈
      α.carrier m := α.actVal_mem _ _ _
  have hcongr_m : α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
      (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
      (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) =
      α.actVal m (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hdm_mem :=
    actVal_congr_left α hinv_eq _ _
  have hu_prod_mem : α.unit hα (𝒢.inv m) * α.unit hα (𝒢.inv h) ∈ α.carrier (𝒢.inv m) :=
    (α.ideal_ran (𝒢.inv m)
      (by rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hm_hinv]
          exact α.le_ran _ (α.unit_mem hα _))
      (α.unit_mem hα (𝒢.inv m))).2
  have hprod_mul_unit : (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) *
      (α.unit hα (𝒢.inv m) * α.unit hα (𝒢.inv h)) =
      (d.1 * α.unit hα (𝒢.inv h)) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk) := by
    have h1 : α.unit hα (𝒢.mul (𝒢.inv h) k hhk) * α.unit hα (𝒢.inv m) =
        α.unit hα (𝒢.mul (𝒢.inv h) k hhk) := by
      rw [← hm_inv]
      exact α.mul_unit_of_mem hα (α.unit_mem hα (𝒢.inv m))
    calc (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) *
          (α.unit hα (𝒢.inv m) * α.unit hα (𝒢.inv h))
        = (d.1 * (α.unit hα (𝒢.mul (𝒢.inv h) k hhk) * α.unit hα (𝒢.inv m))) *
            α.unit hα (𝒢.inv h) := by simp only [_root_.mul_assoc]
      _ = (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) * α.unit hα (𝒢.inv h) := by rw [h1]
      _ = d.1 * (α.unit hα (𝒢.mul (𝒢.inv h) k hhk) * α.unit hα (𝒢.inv h)) :=
            _root_.mul_assoc _ _ _
      _ = d.1 * (α.unit hα (𝒢.inv h) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) := by
            rw [(α.unit_central_idempotent hα (𝒢.inv h)).2]
      _ = (d.1 * α.unit hα (𝒢.inv h)) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk) :=
            (_root_.mul_assoc _ _ _).symm
  have hd_hinv_hk_mem_m : (d.1 * α.unit hα (𝒢.inv h)) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk) ∈
      α.carrier (𝒢.inv m) := by
    rw [← hprod_mul_unit]
    exact (α.carrier (𝒢.inv m)).mul_mem hdm_mem hu_prod_mem
  have hd_hinv_hk_mem_h : (d.1 * α.unit hα (𝒢.inv h)) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk) ∈
      α.carrier (𝒢.inv h) := by
    have hran_hk : 𝒢.ran (𝒢.mul (𝒢.inv h) k hhk) = 𝒢.dom h :=
      (𝒢.ran_mul hhk).trans (𝒢.ran_inv h)
    have h_dom : α.unit hα (𝒢.mul (𝒢.inv h) k hhk) ∈ α.carrier (𝒢.ran (𝒢.inv h)) := by
      rw [𝒢.ran_inv, ← hran_hk]; exact α.le_ran _ (α.unit_mem hα _)
    exact (α.ideal_ran (𝒢.inv h) h_dom (mul_unit_mem_carrier_self α hα d.1 (𝒢.inv h))).2
  have hcomp_h_hk : 𝒢.Comp h (𝒢.mul (𝒢.inv h) k hhk) :=
    𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.ran_mul hhk).trans (𝒢.ran_inv h)).symm
  have hprod_h_hk : 𝒢.mul h (𝒢.mul (𝒢.inv h) k hhk) hcomp_h_hk = k :=
    comp_inv_mul_eq hreq hhk
  have hunit_h := α.actVal_unit_mul_unit hα hcomp_h_hk
  rw [hprod_h_hk] at hunit_h
  have hu_hinv_hk_eq : (d.1 * α.unit hα (𝒢.inv h)) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk) =
      (d.1 * α.unit hα (𝒢.inv h)) *
        (α.unit hα (𝒢.inv h) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) := by
    rw [← _root_.mul_assoc, α.mul_unit_of_mem hα (mul_unit_mem_carrier_self α hα d.1 (𝒢.inv h))]
  have hv_inv : α.unit hα (𝒢.inv h) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk) ∈
      α.carrier (𝒢.inv h) :=
    (α.ideal_ran (𝒢.inv h)
      (by rw [𝒢.ran_inv, ← (𝒢.ran_mul hhk).trans (𝒢.ran_inv h)]
          exact α.le_ran _ (α.unit_mem hα _))
      (α.unit_mem hα (𝒢.inv h))).2
  have hact_h_eval : α.actVal h ((d.1 * α.unit hα (𝒢.inv h)) *
      α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hd_hinv_hk_mem_h = u * α.unit hα k := by
    calc α.actVal h ((d.1 * α.unit hα (𝒢.inv h)) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
          hd_hinv_hk_mem_h
        = α.actVal h ((d.1 * α.unit hα (𝒢.inv h)) *
            (α.unit hα (𝒢.inv h) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)))
            ((α.carrier (𝒢.inv h)).mul_mem (mul_unit_mem_carrier_self α hα d.1 (𝒢.inv h))
              hv_inv) := α.actVal_congr hu_hinv_hk_eq _ _
      _ = u * α.actVal h (α.unit hα (𝒢.inv h) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hv_inv :=
            α.actVal_mul h (mul_unit_mem_carrier_self α hα d.1 (𝒢.inv h)) hv_inv
      _ = u * (α.unit hα h * α.unit hα k) := by rw [hunit_h]
      _ = (u * α.unit hα h) * α.unit hα k := (_root_.mul_assoc _ _ _).symm
      _ = u * α.unit hα k := by rw [α.mul_unit_of_mem hα (α.actVal_mem _ _ _)]
  have hmem_k : α.actVal h ((d.1 * α.unit hα (𝒢.inv h)) *
      α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hd_hinv_hk_mem_h ∈ α.carrier (𝒢.inv (𝒢.inv k)) := by
    rw [hact_h_eval, 𝒢.inv_inv]
    exact mul_unit_mem_carrier_self α hα u k
  have hact_comp := α.act_comp hcomp_kh hd_hinv_hk_mem_h hmem_k hd_hinv_hk_mem_m
  calc α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
        (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) * α.unit hα (𝒢.inv k)
      = α.actVal m (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hdm_mem *
          α.unit hα (𝒢.inv k) := by rw [hcongr_m]
    _ = (α.actVal m (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hdm_mem * α.unit hα m) *
          α.unit hα (𝒢.inv k) := by rw [α.mul_unit_of_mem hα hm_act_mem]
    _ = α.actVal m (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hdm_mem *
          (α.unit hα m * α.unit hα (𝒢.inv k)) := _root_.mul_assoc _ _ _
    _ = α.actVal m (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hdm_mem *
          α.actVal m (α.unit hα (𝒢.inv m) * α.unit hα (𝒢.inv h)) hu_prod_mem := by rw [hunit_m]
    _ = α.actVal m ((d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) *
          (α.unit hα (𝒢.inv m) * α.unit hα (𝒢.inv h)))
          ((α.carrier (𝒢.inv m)).mul_mem hdm_mem hu_prod_mem) :=
          (α.actVal_mul m hdm_mem hu_prod_mem).symm
    _ = α.actVal m ((d.1 * α.unit hα (𝒢.inv h)) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
          hd_hinv_hk_mem_m := α.actVal_congr hprod_mul_unit _ _
    _ = α.actVal (𝒢.inv k) (α.actVal h ((d.1 * α.unit hα (𝒢.inv h)) *
          α.unit hα (𝒢.mul (𝒢.inv h) k hhk)) hd_hinv_hk_mem_h) hmem_k := hact_comp.symm
    _ = α.actVal (𝒢.inv k) (u * α.unit hα k)
          (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα u k) :=
          α.actVal_congr hact_h_eval _ _

private lemma ambientActVal_canonGen_of_ran_eq {h k : G} (hreq : 𝒢.ran h = 𝒢.ran k)
    (d : α.carrier (𝒢.dom h)) :
    let hhk : 𝒢.Comp (𝒢.inv h) k :=
      𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv h).trans hreq)
    ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 k =
      canonEmbFun α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d (𝒢.mul (𝒢.inv h) k hhk) := by
  intro hhk
  have hrkh : 𝒢.ran k ≤ 𝒢.ran h := hreq.symm.le
  let x := hOG.restrict (𝒢.inv h) (𝒢.ran k) (𝒢.isIdentity_ran k) (by rw [𝒢.dom_inv]; exact hrkh)
  have hx_eq : x = 𝒢.inv h :=
    (hOG.restrict_unique (𝒢.isIdentity_ran k) (by rw [𝒢.dom_inv]; exact hrkh) le_rfl
      ((𝒢.dom_inv h).trans hreq)).symm
  have hxh : 𝒢.Comp x k := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
  have hmul_eq : 𝒢.mul x k hxh = 𝒢.mul (𝒢.inv h) k hhk := by congr 1
  rw [ambientActVal_of_le hOG h _ hrkh, canonEmb_apply]
  change canonEmbFun α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d (𝒢.mul x k hxh) = _
  rw [hmul_eq]

/-- Right-ideal generator identity $\gamma_h(\varphi_{d(h)}(d)) \cdot \varphi_e(b) \in
\varphi_e(A_e)$ for $r(h) \le e$. -/
lemma canonGen_mul_canonEmb (e : 𝒢.identities) {h : G} (hhe : 𝒢.ran h ≤ e.1)
    (d : α.carrier (𝒢.dom h)) (b : α.carrier e.1) :
    ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 *
      canonEmbFun α hα e b ∈ Set.range (canonEmbFun α hα e) := by
  by_cases hreq : 𝒢.ran h = e.1
  · let u := α.actVal h (d.1 * α.unit hα (𝒢.inv h))
      (mul_unit_mem_carrier_self α hα d.1 (𝒢.inv h))
    have hu_mem : u * b.1 ∈ α.carrier e.1 := by
      have hu_h : u ∈ α.carrier h := α.actVal_mem _ _ _
      have hu_e : u ∈ α.carrier e.1 := hreq ▸ α.le_ran h hu_h
      exact (α.carrier e.1).mul_mem hu_e b.2
    refine ⟨⟨u * b.1, hu_mem⟩, ?_⟩
    ext k
    simp only [Pi.mul_apply]
    by_cases hrk : 𝒢.ran k = e.1
    · have hrhk : 𝒢.ran h = 𝒢.ran k := hreq.trans hrk.symm
      have hhk : 𝒢.Comp (𝒢.inv h) k :=
        𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv h).trans hrhk)
      have hran_hk : 𝒢.ran (𝒢.mul (𝒢.inv h) k hhk) = 𝒢.dom h :=
        (𝒢.ran_mul hhk).trans (𝒢.ran_inv h)
      have hlhs1 := ambientActVal_canonGen_of_ran_eq hOG α hα hrhk d
      have hlhs2 : canonEmbFun α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d (𝒢.mul (𝒢.inv h) k hhk) =
          α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
            (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
            (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) :=
        canonEmbFun_of_ran_eq α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d hran_hk
      have h_b := canonEmbFun_of_ran_eq α hα e b hrk
      have h_ub := canonEmbFun_of_ran_eq α hα e ⟨u * b.1, hu_mem⟩ hrk
      have heval := canonGen_eval_mul_unit_eq α hα hrhk d
      rw [hlhs1, hlhs2, h_b, h_ub]
      have hkb_mem : α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
          (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) ∈
          α.carrier (𝒢.inv k) := α.actVal_mem _ _ _
      have hpull : α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
          (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
          (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) *
          α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
          (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) =
          α.actVal (𝒢.inv k) (u * α.unit hα k)
            (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα u k) *
          α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
            (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) := by
        calc α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
              (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
              (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) *
            α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
              (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k)
            = α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
                (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) *
              (α.unit hα (𝒢.inv k) * α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k)) := by
                rw [α.unit_mul_of_mem hα hkb_mem]
          _ = (α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
                (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) *
                α.unit hα (𝒢.inv k)) *
              α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) :=
                (_root_.mul_assoc _ _ _).symm
          _ = α.actVal (𝒢.inv k) (u * α.unit hα k)
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα u k) *
              α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) := by
                rw [heval]
      rw [hpull]
      have hm := α.actVal_mul (𝒢.inv k)
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα u k)
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k)
      refine (hm.symm.trans (α.actVal_congr ?_ _ _)).symm
      have hk_unit : α.unit hα k * (b.1 * α.unit hα k) = b.1 * α.unit hα k :=
        α.unit_mul_of_mem hα (mul_unit_mem_carrier_self α hα b.1 k)
      calc (u * α.unit hα k) * (b.1 * α.unit hα k)
          = u * (α.unit hα k * (b.1 * α.unit hα k)) := _root_.mul_assoc _ _ _
        _ = u * (b.1 * α.unit hα k) := by rw [hk_unit]
        _ = (u * b.1) * α.unit hα k := (_root_.mul_assoc _ _ _).symm
    · have hb0 : canonEmbFun α hα e b k = 0 := canonEmbFun_of_ran_ne α hα e b hrk
      have hub0 : canonEmbFun α hα e ⟨u * b.1, hu_mem⟩ k = 0 :=
        canonEmbFun_of_ran_ne α hα e ⟨u * b.1, hu_mem⟩ hrk
      rw [hb0, hub0, mul_zero]
  · refine ⟨0, ?_⟩
    ext k
    simp only [Pi.mul_apply]
    by_cases hrk : 𝒢.ran k = e.1
    · have nhrk : ¬(𝒢.ran k ≤ 𝒢.ran h) := fun hle ↦ hreq (le_antisymm hhe (hrk ▸ hle))
      have hl0 : ambientActVal hOG h
          (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 k = 0 :=
        ambientActVal_of_not_le hOG h _ nhrk
      have hr0 : canonEmbFun α hα e 0 k = 0 := by
        rw [canonEmbFun_of_ran_eq α hα e 0 hrk]; simp [α.actVal_zero]
      rw [hl0, hr0, zero_mul]
    · have hb0 : canonEmbFun α hα e b k = 0 := canonEmbFun_of_ran_ne α hα e b hrk
      have hr0 : canonEmbFun α hα e 0 k = 0 := canonEmbFun_of_ran_ne α hα e 0 hrk
      rw [hb0, hr0, mul_zero]

/-- Left-ideal generator identity $\varphi_e(b) \cdot \gamma_h(\varphi_{d(h)}(d)) \in
\varphi_e(A_e)$ for $r(h) \le e$. -/
lemma canonEmb_mul_canonGen (e : 𝒢.identities) {h : G} (hhe : 𝒢.ran h ≤ e.1)
    (d : α.carrier (𝒢.dom h)) (b : α.carrier e.1) :
    canonEmbFun α hα e b *
      ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 ∈
      Set.range (canonEmbFun α hα e) := by
  by_cases hreq : 𝒢.ran h = e.1
  · let u := α.actVal h (d.1 * α.unit hα (𝒢.inv h))
      (mul_unit_mem_carrier_self α hα d.1 (𝒢.inv h))
    have hu_mem : b.1 * u ∈ α.carrier e.1 := by
      have hu_h : u ∈ α.carrier h := α.actVal_mem _ _ _
      have hu_e : u ∈ α.carrier e.1 := hreq ▸ α.le_ran h hu_h
      exact (α.carrier e.1).mul_mem b.2 hu_e
    refine ⟨⟨b.1 * u, hu_mem⟩, ?_⟩
    ext k
    simp only [Pi.mul_apply]
    by_cases hrk : 𝒢.ran k = e.1
    · have hrhk : 𝒢.ran h = 𝒢.ran k := hreq.trans hrk.symm
      have hhk : 𝒢.Comp (𝒢.inv h) k :=
        𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv h).trans hrhk)
      have hran_hk : 𝒢.ran (𝒢.mul (𝒢.inv h) k hhk) = 𝒢.dom h :=
        (𝒢.ran_mul hhk).trans (𝒢.ran_inv h)
      have hrhs1 := ambientActVal_canonGen_of_ran_eq hOG α hα hrhk d
      have hrhs2 : canonEmbFun α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d (𝒢.mul (𝒢.inv h) k hhk) =
          α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
            (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
            (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) :=
        canonEmbFun_of_ran_eq α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d hran_hk
      have h_b := canonEmbFun_of_ran_eq α hα e b hrk
      have h_bu := canonEmbFun_of_ran_eq α hα e ⟨b.1 * u, hu_mem⟩ hrk
      have heval := canonGen_eval_mul_unit_eq α hα hrhk d
      rw [hrhs1, hrhs2, h_b, h_bu]
      have hkb_mem : α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
          (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) ∈
          α.carrier (𝒢.inv k) := α.actVal_mem _ _ _
      have hpull : α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
            (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) *
          α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
            (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
            (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) =
          α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
            (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) *
          α.actVal (𝒢.inv k) (u * α.unit hα k)
            (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα u k) := by
        calc α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
              (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) *
            α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
              (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
              (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _)
            = (α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) *
                α.unit hα (𝒢.inv k)) *
              α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
                (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) := by
                rw [α.mul_unit_of_mem hα hkb_mem]
          _ = α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) *
              (α.unit hα (𝒢.inv k) *
                α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
                  (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
                  (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _)) :=
                _root_.mul_assoc _ _ _
          _ = α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) *
              (α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
                (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) *
                α.unit hα (𝒢.inv k)) := by
                rw [(α.unit_central_idempotent hα (𝒢.inv k)).2]
          _ = α.actVal (𝒢.inv k) (b.1 * α.unit hα k)
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k) *
              α.actVal (𝒢.inv k) (u * α.unit hα k)
                (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα u k) := by
                rw [heval]
      rw [hpull]
      have hm := α.actVal_mul (𝒢.inv k)
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 k)
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα u k)
      refine (hm.symm.trans (α.actVal_congr ?_ _ _)).symm
      have hcomm : α.unit hα k * u = u * α.unit hα k := (α.unit_central_idempotent hα k).2 u
      calc (b.1 * α.unit hα k) * (u * α.unit hα k)
          = (b.1 * (α.unit hα k * u)) * α.unit hα k := by simp only [_root_.mul_assoc]
        _ = (b.1 * (u * α.unit hα k)) * α.unit hα k := by rw [hcomm]
        _ = ((b.1 * u) * α.unit hα k) * α.unit hα k := by rw [← _root_.mul_assoc b.1]
        _ = (b.1 * u) * α.unit hα k :=
            α.mul_unit_of_mem hα (mul_unit_mem_carrier_self α hα (b.1 * u) k)
    · have hb0 : canonEmbFun α hα e b k = 0 := canonEmbFun_of_ran_ne α hα e b hrk
      have hbu0 : canonEmbFun α hα e ⟨b.1 * u, hu_mem⟩ k = 0 :=
        canonEmbFun_of_ran_ne α hα e ⟨b.1 * u, hu_mem⟩ hrk
      rw [hb0, hbu0, zero_mul]
  · refine ⟨0, ?_⟩
    ext k
    simp only [Pi.mul_apply]
    by_cases hrk : 𝒢.ran k = e.1
    · have nhrk : ¬(𝒢.ran k ≤ 𝒢.ran h) := fun hle ↦ hreq (le_antisymm hhe (hrk ▸ hle))
      have hr0 : ambientActVal hOG h
          (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 k = 0 :=
        ambientActVal_of_not_le hOG h _ nhrk
      have h0 : canonEmbFun α hα e 0 k = 0 := by
        rw [canonEmbFun_of_ran_eq α hα e 0 hrk]; simp [α.actVal_zero]
      rw [hr0, h0, mul_zero]
    · have hb0 : canonEmbFun α hα e b k = 0 := canonEmbFun_of_ran_ne α hα e b hrk
      have h0 : canonEmbFun α hα e 0 k = 0 := canonEmbFun_of_ran_ne α hα e 0 hrk
      rw [hb0, h0, zero_mul]

/-- Two-sided ideal property $\varphi_e(A_e) \triangleleft B_e$. -/
theorem canonEmb_ideal (e : 𝒢.identities) {y : G → A}
    (hy : y ∈ canonCarrier hOG α hα e.1) (b : α.carrier e.1) :
    y * canonEmbFun α hα e b ∈ Set.range (canonEmbFun α hα e) ∧
      canonEmbFun α hα e b * y ∈ Set.range (canonEmbFun α hα e) := by
  induction hy using canonCarrier_induction hOG α hα e.1 generalizing b with
  | mem h hhe d =>
    rw [𝒢.ran_eq_of_isIdentity e.2] at hhe
    exact ⟨canonGen_mul_canonEmb hOG α hα e hhe d b, canonEmb_mul_canonGen hOG α hα e hhe d b⟩
  | zero =>
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · ext k; simp only [Pi.mul_apply, Pi.zero_apply, zero_mul]
      rw [canonEmbFun_zero]
      rfl
    · ext k; simp only [Pi.mul_apply, Pi.zero_apply, mul_zero]
      rw [canonEmbFun_zero]
      rfl
  | add u v _ _ ihu ihv =>
    obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := ihu b
    obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := ihv b
    refine ⟨⟨a1 + b1, ?_⟩, ⟨a2 + b2, ?_⟩⟩
    · rw [canonEmbFun_add α hα e a1 b1, ha1, hb1, _root_.add_mul]
    · rw [canonEmbFun_add α hα e a2 b2, ha2, hb2, _root_.mul_add]
  | neg u _ ihu =>
    obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := ihu b
    refine ⟨⟨-a1, ?_⟩, ⟨-a2, ?_⟩⟩
    · rw [canonEmbFun_neg α hα e a1, ha1, neg_mul]
    · rw [canonEmbFun_neg α hα e a2, ha2, mul_neg]
  | mul u v _ _ ihu ihv =>
    obtain ⟨⟨b1, hb1⟩, _⟩ := ihv b
    obtain ⟨⟨c1, hc1⟩, _⟩ := ihu b1
    obtain ⟨_, ⟨a2, ha2⟩⟩ := ihu b
    obtain ⟨_, ⟨d2, hd2⟩⟩ := ihv a2
    exact ⟨⟨c1, by rw [_root_.mul_assoc, ← hb1, hc1]⟩,
      ⟨d2, by rw [← _root_.mul_assoc, ← ha2, hd2]⟩⟩

private lemma canonGen_mul_canonGen_mem {h₁ h₂ : G}
    (d₁ : α.carrier (𝒢.dom h₁)) (d₂ : α.carrier (𝒢.dom h₂)) :
    (∃ d' : α.carrier (𝒢.dom h₁),
      ambientActVal hOG h₁ (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d₁).1 *
        ambientActVal hOG h₂ (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d₂).1 =
        ambientActVal hOG h₁ (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d').1) ∧
    (∃ d'' : α.carrier (𝒢.dom h₂),
      ambientActVal hOG h₁ (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d₁).1 *
        ambientActVal hOG h₂ (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d₂).1 =
        ambientActVal hOG h₂ (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d'').1) := by
  set g₁ := ambientActVal hOG h₁ (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d₁).1
  set g₂ := ambientActVal hOG h₂ (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d₂).1
  by_cases hreq : 𝒢.ran h₁ = 𝒢.ran h₂
  · have hg₁_mem : g₁ ∈ canonCarrier hOG α hα h₂ := by
      rw [canonCarrier_eq_ran, ← hreq, ← canonCarrier_eq_ran]
      exact subset_canonCarrier hOG α hα le_rfl d₁
    have hinv_g₁ : ambientActVal hOG (𝒢.inv h₂) g₁ ∈
        canonCarrier hOG α hα (𝒢.inv h₂) :=
      ambientActVal_mem_canonCarrier hOG α hα (𝒢.inv h₂) (by rwa [𝒢.inv_inv])
    have hinv_g₁_dom : ambientActVal hOG (𝒢.inv h₂) g₁ ∈
        canonCarrier hOG α hα (𝒢.dom h₂) := by
      rwa [canonCarrier_eq_ran, 𝒢.ran_inv] at hinv_g₁
    obtain ⟨d'', hd''⟩ := (canonEmb_ideal hOG α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩
      hinv_g₁_dom d₂).1
    have hprod2 : g₁ * g₂ =
        ambientActVal hOG h₂ (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d'').1 := by
      have hg₁_f : g₁ ∈ ambientCarrier 𝒢 A (𝒢.inv (𝒢.inv h₂)) := by
        rw [𝒢.inv_inv]
        exact canonCarrier_le_ambientCarrier hOG α hα h₂ hg₁_mem
      calc g₁ * g₂
          = ambientActVal hOG h₂ (ambientActVal hOG (𝒢.inv h₂) g₁) *
              ambientActVal hOG h₂ (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d₂).1 := by
            have hinv_id := ambientActVal_inv_apply hOG (𝒢.inv h₂) hg₁_f
            rw [𝒢.inv_inv] at hinv_id
            rw [hinv_id]
        _ = ambientActVal hOG h₂ (ambientActVal hOG (𝒢.inv h₂) g₁ *
              canonEmbFun α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d₂) := by
            rw [← canonEmb_apply α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d₂]
            exact (ambientActVal_mul hOG h₂ _ _).symm
        _ = ambientActVal hOG h₂ (canonEmbFun α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d'') := by
            rw [hd'']
        _ = ambientActVal hOG h₂
              (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d'').1 := by
            rw [canonEmb_apply]
    have hg₂_mem : g₂ ∈ canonCarrier hOG α hα h₁ := by
      rw [canonCarrier_eq_ran, hreq, ← canonCarrier_eq_ran]
      exact subset_canonCarrier hOG α hα le_rfl d₂
    have hinv_g₂ : ambientActVal hOG (𝒢.inv h₁) g₂ ∈
        canonCarrier hOG α hα (𝒢.inv h₁) :=
      ambientActVal_mem_canonCarrier hOG α hα (𝒢.inv h₁) (by rwa [𝒢.inv_inv])
    have hinv_g₂_dom : ambientActVal hOG (𝒢.inv h₁) g₂ ∈
        canonCarrier hOG α hα (𝒢.dom h₁) := by
      rwa [canonCarrier_eq_ran, 𝒢.ran_inv] at hinv_g₂
    obtain ⟨d', hd'⟩ := (canonEmb_ideal hOG α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩
      hinv_g₂_dom d₁).2
    have hprod1 : g₁ * g₂ =
        ambientActVal hOG h₁ (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d').1 := by
      have hg₂_f : g₂ ∈ ambientCarrier 𝒢 A (𝒢.inv (𝒢.inv h₁)) := by
        rw [𝒢.inv_inv]
        exact canonCarrier_le_ambientCarrier hOG α hα h₁ hg₂_mem
      calc g₁ * g₂
          = ambientActVal hOG h₁ (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d₁).1 *
              ambientActVal hOG h₁ (ambientActVal hOG (𝒢.inv h₁) g₂) := by
            have hinv_id := ambientActVal_inv_apply hOG (𝒢.inv h₁) hg₂_f
            rw [𝒢.inv_inv] at hinv_id
            rw [hinv_id]
        _ = ambientActVal hOG h₁ (canonEmbFun α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d₁ *
              ambientActVal hOG (𝒢.inv h₁) g₂) := by
            rw [← canonEmb_apply α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d₁]
            exact (ambientActVal_mul hOG h₁ _ _).symm
        _ = ambientActVal hOG h₁ (canonEmbFun α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d') := by
            rw [hd']
        _ = ambientActVal hOG h₁
              (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d').1 := by
            rw [canonEmb_apply]
    exact ⟨⟨d', hprod1⟩, ⟨d'', hprod2⟩⟩
  · have hzero : g₁ * g₂ = 0 := by
      ext k
      simp only [Pi.mul_apply, Pi.zero_apply]
      by_cases hrk : 𝒢.ran k = 𝒢.ran h₁
      · have h0 := ambientActVal_canonEmb_eq_zero_of_ran_ne hOG α hα h₂ d₂
          (fun hr2 ↦ hreq (hrk.symm.trans hr2))
        have hg2 : g₂ k = 0 := h0
        rw [hg2, mul_zero]
      · have h0 := ambientActVal_canonEmb_eq_zero_of_ran_ne hOG α hα h₁ d₁ hrk
        have hg1 : g₁ k = 0 := h0
        rw [hg1, zero_mul]
    have h0_1 : ambientActVal hOG h₁
        (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ 0).1 = 0 := by
      rw [canonEmb_apply, canonEmbFun_zero]
      exact ambientActVal_zero hOG h₁
    have h0_2 : ambientActVal hOG h₂
        (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ 0).1 = 0 := by
      rw [canonEmb_apply, canonEmbFun_zero]
      exact ambientActVal_zero hOG h₂
    exact ⟨⟨0, hzero.trans h0_1.symm⟩, ⟨0, hzero.trans h0_2.symm⟩⟩

private lemma canonGen_mul_canonCarrier (h₁ g₂ : G) (d₁ : α.carrier (𝒢.dom h₁)) {y : G → A}
    (hy : y ∈ canonCarrier hOG α hα g₂) :
    ∃ d' : α.carrier (𝒢.dom h₁),
      ambientActVal hOG h₁ (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d₁).1 * y =
        ambientActVal hOG h₁ (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ d').1 := by
  induction hy using canonCarrier_induction hOG α hα g₂ generalizing d₁ with
  | mem h₂ _ d₂ =>
    exact (canonGen_mul_canonGen_mem hOG α hα d₁ d₂).1
  | zero =>
    refine ⟨0, ?_⟩
    have hm := congrArg Subtype.val
      (map_zero (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩))
    rw [mul_zero, hm]
    exact (ambientActVal_zero hOG h₁).symm
  | add a b _ _ iha ihb =>
    obtain ⟨da, ha⟩ := iha d₁
    obtain ⟨db, hb⟩ := ihb d₁
    refine ⟨da + db, ?_⟩
    have hm : (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ (da + db)).1 =
        (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ da).1 +
          (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ db).1 :=
      congrArg Subtype.val (map_add (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩) da db)
    rw [_root_.mul_add, ha, hb, hm, ambientActVal_add]
  | neg a _ iha =>
    obtain ⟨da, ha⟩ := iha d₁
    refine ⟨-da, ?_⟩
    have hm : (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ (-da)).1 =
        -(canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩ da).1 :=
      congrArg Subtype.val (map_neg (canonEmb α hα ⟨𝒢.dom h₁, 𝒢.isIdentity_dom h₁⟩) da)
    rw [mul_neg, ha, hm, ambientActVal_neg]
  | mul a b _ _ iha ihb =>
    obtain ⟨da, ha⟩ := iha d₁
    obtain ⟨dab, hab⟩ := ihb da
    exact ⟨dab, by rw [← _root_.mul_assoc, ha, hab]⟩

private lemma canonCarrier_mul_canonGen (g₁ h₂ : G) {x : G → A}
    (hx : x ∈ canonCarrier hOG α hα g₁) (d₂ : α.carrier (𝒢.dom h₂)) :
    ∃ d'' : α.carrier (𝒢.dom h₂),
      x * ambientActVal hOG h₂ (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d₂).1 =
        ambientActVal hOG h₂ (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d'').1 := by
  induction hx using canonCarrier_induction hOG α hα g₁ generalizing d₂ with
  | mem h₁ _ d₁ =>
    exact (canonGen_mul_canonGen_mem hOG α hα d₁ d₂).2
  | zero =>
    refine ⟨0, ?_⟩
    have hm := congrArg Subtype.val
      (map_zero (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩))
    rw [zero_mul, hm]
    exact (ambientActVal_zero hOG h₂).symm
  | add a b _ _ iha ihb =>
    obtain ⟨da, ha⟩ := iha d₂
    obtain ⟨db, hb⟩ := ihb d₂
    refine ⟨da + db, ?_⟩
    have hm : (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ (da + db)).1 =
        (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ da).1 +
          (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ db).1 :=
      congrArg Subtype.val (map_add (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩) da db)
    rw [_root_.add_mul, ha, hb, hm, ambientActVal_add]
  | neg a _ iha =>
    obtain ⟨da, ha⟩ := iha d₂
    refine ⟨-da, ?_⟩
    have hm : (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ (-da)).1 =
        -(canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ da).1 :=
      congrArg Subtype.val (map_neg (canonEmb α hα ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩) da)
    rw [neg_mul, ha, hm, ambientActVal_neg]
  | mul a b _ _ iha ihb =>
    obtain ⟨db, hb⟩ := ihb d₂
    obtain ⟨dab, hab⟩ := iha db
    exact ⟨dab, by rw [_root_.mul_assoc, hb, hab]⟩

/-- Product closure $B_{g_1} B_{g_2} \subseteq B_{g_1} \cap B_{g_2}$. -/
theorem canonCarrier_mul_mem_both (g₁ g₂ : G) {x y : G → A}
    (hx : x ∈ canonCarrier hOG α hα g₁) (hy : y ∈ canonCarrier hOG α hα g₂) :
    x * y ∈ canonCarrier hOG α hα g₁ ∧ x * y ∈ canonCarrier hOG α hα g₂ := by
  have hright : ∀ z ∈ canonCarrier hOG α hα g₁, ∀ w ∈ canonCarrier hOG α hα g₂,
      z * w ∈ canonCarrier hOG α hα g₂ := by
    intro z hz w hw
    induction hw using canonCarrier_induction hOG α hα g₂ with
    | mem h₂ hrh₂ d₂ =>
      obtain ⟨d'', hd''⟩ := canonCarrier_mul_canonGen hOG α hα g₁ h₂ hz d₂
      rw [hd'']
      exact subset_canonCarrier hOG α hα hrh₂ d''
    | zero => rw [mul_zero]; exact (canonCarrier hOG α hα g₂).zero_mem
    | add a b _ _ iha ihb =>
      rw [_root_.mul_add]; exact (canonCarrier hOG α hα g₂).add_mem iha ihb
    | neg a _ iha => rw [mul_neg]; exact (canonCarrier hOG α hα g₂).neg_mem iha
    | mul a b _ hb iha _ =>
      rw [← _root_.mul_assoc]; exact (canonCarrier hOG α hα g₂).mul_mem iha hb
  have hleft : ∀ z ∈ canonCarrier hOG α hα g₁, ∀ w ∈ canonCarrier hOG α hα g₂,
      z * w ∈ canonCarrier hOG α hα g₁ := by
    intro z hz w hw
    induction hz using canonCarrier_induction hOG α hα g₁ with
    | mem h₁ hrh₁ d₁ =>
      obtain ⟨d', hd'⟩ := canonGen_mul_canonCarrier hOG α hα h₁ g₂ d₁ hw
      rw [hd']
      exact subset_canonCarrier hOG α hα hrh₁ d'
    | zero => rw [zero_mul]; exact (canonCarrier hOG α hα g₁).zero_mem
    | add a b _ _ iha ihb =>
      rw [_root_.add_mul]; exact (canonCarrier hOG α hα g₁).add_mem iha ihb
    | neg a _ iha => rw [neg_mul]; exact (canonCarrier hOG α hα g₁).neg_mem iha
    | mul a b ha _ _ ihb =>
      rw [_root_.mul_assoc]; exact (canonCarrier hOG α hα g₁).mul_mem ha ihb
  exact ⟨hleft x hx y hy, hright x hx y hy⟩

/-- Additive generation $B_g = \sum_{r(h) \le r(g)} \gamma_h(\varphi_{d(h)}(A_{d(h)}))$ of the
canonical carrier subrings. -/
theorem canonCarrier_toAddSubgroup_eq (g : G) :
    (canonCarrier hOG α hα g).toAddSubgroup =
      AddSubgroup.closure
        {f : G → A | ∃ (h : G) (_ : 𝒢.ran h ≤ 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
          f = ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1} := by
  let Gen : Set (G → A) :=
    {f : G → A | ∃ (h : G) (_ : 𝒢.ran h ≤ 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
      f = ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1}
  let S_add : AddSubgroup (G → A) := AddSubgroup.closure Gen
  have hmul : ∀ {x y : G → A}, x ∈ S_add → y ∈ S_add → x * y ∈ S_add := by
    intro x y hx hy
    induction hx using AddSubgroup.closure_induction with
    | mem x₁ hx₁ =>
      obtain ⟨h₁, hr₁, d₁, rfl⟩ := hx₁
      induction hy using AddSubgroup.closure_induction with
      | mem y₁ hy₁ =>
        obtain ⟨h₂, _, d₂, rfl⟩ := hy₁
        obtain ⟨d', hd'⟩ := (canonGen_mul_canonGen_mem hOG α hα d₁ d₂).1
        rw [hd']
        exact AddSubgroup.subset_closure ⟨h₁, hr₁, d', rfl⟩
      | zero => rw [mul_zero]; exact S_add.zero_mem
      | add u v _ _ ihu ihv => rw [_root_.mul_add]; exact S_add.add_mem ihu ihv
      | neg u _ ihu => rw [mul_neg]; exact S_add.neg_mem ihu
    | zero => rw [zero_mul]; exact S_add.zero_mem
    | add u v _ _ ihu ihv => rw [_root_.add_mul]; exact S_add.add_mem ihu ihv
    | neg u _ ihu => rw [neg_mul]; exact S_add.neg_mem ihu
  let S_ring : NonUnitalSubring (G → A) :=
    { carrier := (S_add : Set (G → A))
      zero_mem' := S_add.zero_mem
      add_mem' := fun ha hb ↦ S_add.add_mem ha hb
      neg_mem' := fun ha ↦ S_add.neg_mem ha
      mul_mem' := fun ha hb ↦ hmul ha hb }
  have hle1 : canonCarrier hOG α hα g ≤ S_ring :=
    (canonCarrier_le_iff hOG α hα g S_ring).mpr fun h hr d ↦
      AddSubgroup.subset_closure ⟨h, hr, d, rfl⟩
  have hle2 : S_add ≤ (canonCarrier hOG α hα g).toAddSubgroup := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨h, hr, d, rfl⟩ := hb
      exact subset_canonCarrier hOG α hα hr d
    | zero => exact (canonCarrier hOG α hα g).zero_mem
    | add _ _ _ _ ih₁ ih₂ => exact (canonCarrier hOG α hα g).add_mem ih₁ ih₂
    | neg _ _ ih => exact (canonCarrier hOG α hα g).neg_mem ih
  exact le_antisymm hle1 hle2

end CanonicalIdeal

end Papers.arxiv_2402_16758
