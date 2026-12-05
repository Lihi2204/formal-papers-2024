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

public import Papers.arxiv_2402_16758.Globalization

/-!
# Canonical Ordered Globalization: Ambient Action and Embeddings

Formalizes the ambient function-ring construction, canonical embeddings $\varphi_e : A_e \to F_e$,
generated subrings $B_g \subseteq F_g$, equivariance, intersection recovery, and local-unit
idempotent generators from the proof of Theorem 3.6 of Lautenschlaeger and
Tamusiunas (`arXiv:2402.16758`).

## Main declarations
- `Papers.arxiv_2402_16758.ambientCarrier`, `Papers.arxiv_2402_16758.ambientActVal`:
  ideals $F_g = \{f : \mathcal{G} \to A \mid f(h) = 0 \text{ whenever } r(h) \not\le r(g)\}$ and
  ambient translations $\gamma_g(f)(h) = f((g^{-1} \mid r(h)) h)$.
- `Papers.arxiv_2402_16758.canonEmbFun`, `Papers.arxiv_2402_16758.canonEmb`:
  canonical injective ring homomorphisms $\varphi_e : A_e \to F_e$.
- `Papers.arxiv_2402_16758.canonGenSet`, `Papers.arxiv_2402_16758.canonCarrier`:
  generating sets and subrings $B_g \subseteq F_g$.
- `Papers.arxiv_2402_16758.canonEmb_equivariant`, `Papers.arxiv_2402_16758.canonEmb_carrier`:
  equivariance and intersection-recovery properties of the canonical globalization.
- `Papers.arxiv_2402_16758.canonUnit`: central idempotent local-unit generators $u_h \in B_h$.

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Section 3, Theorem 3.6 (`\label{teoglob}`, lines 247–327): `ambientCarrier`, `ambientActVal`,
    `canonEmb`, `canonCarrier`, `canonEmb_equivariant`, `canonEmb_carrier`.
  - Section 3, Remark 3.7(ii) (lines 382–383): `canonUnit`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u v

/-! ### Ambient Global Action on $\mathcal{F}(\mathcal{G}, A)$ -/

section AmbientAction

/-- Ideal $F_g = \{f : \mathcal{G} \to A \mid f(h) = 0 \text{ whenever } r(h) \not\le r(g)\}$ of
the ambient function ring $\mathcal{F}(\mathcal{G}, A)$. -/
def ambientCarrier {G : Type u} (𝒢 : PartialGroupoid G) [LE G] (A : Type v) [NonUnitalRing A]
    (g : G) : NonUnitalSubring (G → A) where
  carrier := {f : G → A | ∀ h : G, ¬(𝒢.ran h ≤ 𝒢.ran g) → f h = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb h nh := by simp only [Pi.add_apply, ha h nh, hb h nh, add_zero]
  neg_mem' ha h nh := by simp only [Pi.neg_apply, ha h nh, neg_zero]
  mul_mem' ha _ h nh := by simp only [Pi.mul_apply, ha h nh, zero_mul]

section
variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
  (hOG : 𝒢.IsOrderedGroupoid) {A : Type v} [NonUnitalRing A]

/-- Ambient translation $\gamma_g(f)(h) = f((g^{-1} \mid r(h)) h)$ if $r(h) \le r(g)$, and $0$
otherwise. -/
noncomputable def ambientActVal (g : G) (f : G → A) (h : G) : A := by
  classical
  exact if hr : 𝒢.ran h ≤ 𝒢.ran g then
    let x := hOG.restrict (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) (by rw [𝒢.dom_inv]; exact hr)
    have hxh : 𝒢.Comp x h :=
      𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) _)
    f (𝒢.mul x h hxh)
  else 0

lemma ambientActVal_of_le (g : G) (f : G → A) {h : G} (hr : 𝒢.ran h ≤ 𝒢.ran g) :
    ambientActVal hOG g f h =
      f (𝒢.mul (hOG.restrict (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h)
          (by rw [𝒢.dom_inv]; exact hr)) h
        (𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _))) := by
  unfold ambientActVal; split_ifs; rfl

lemma ambientActVal_of_not_le (g : G) (f : G → A) {h : G} (nh : ¬(𝒢.ran h ≤ 𝒢.ran g)) :
    ambientActVal hOG g f h = 0 := by
  unfold ambientActVal; split_ifs; rfl

lemma ambientActVal_mem (g : G) (f : G → A) : ambientActVal hOG g f ∈ ambientCarrier 𝒢 A g :=
  fun _ nh ↦ ambientActVal_of_not_le hOG g f nh

lemma ambientActVal_zero (g : G) : ambientActVal hOG g (0 : G → A) = 0 := by
  ext h; unfold ambientActVal; split_ifs <;> rfl

lemma ambientActVal_add (g : G) (f₁ f₂ : G → A) :
    ambientActVal hOG g (f₁ + f₂) = ambientActVal hOG g f₁ + ambientActVal hOG g f₂ := by
  ext h
  by_cases hr : 𝒢.ran h ≤ 𝒢.ran g
  · simp only [Pi.add_apply, ambientActVal_of_le hOG g _ hr]
  · simp only [Pi.add_apply, ambientActVal_of_not_le hOG g _ hr, add_zero]

lemma ambientActVal_neg (g : G) (f : G → A) :
    ambientActVal hOG g (-f) = -ambientActVal hOG g f := by
  ext h
  by_cases hr : 𝒢.ran h ≤ 𝒢.ran g
  · simp only [Pi.neg_apply, ambientActVal_of_le hOG g _ hr]
  · simp only [Pi.neg_apply, ambientActVal_of_not_le hOG g _ hr, neg_zero]

lemma ambientActVal_mul (g : G) (f₁ f₂ : G → A) :
    ambientActVal hOG g (f₁ * f₂) = ambientActVal hOG g f₁ * ambientActVal hOG g f₂ := by
  ext h
  by_cases hr : 𝒢.ran h ≤ 𝒢.ran g
  · simp only [Pi.mul_apply, ambientActVal_of_le hOG g _ hr]
  · simp only [Pi.mul_apply, ambientActVal_of_not_le hOG g _ hr, mul_zero]

lemma ambientActVal_id {e : G} (he : 𝒢.IsIdentity e) {f : G → A}
    (hf : f ∈ ambientCarrier 𝒢 A (𝒢.inv e)) :
    ambientActVal hOG e f = f := by
  ext h
  by_cases hr : 𝒢.ran h ≤ 𝒢.ran e
  · rw [ambientActVal_of_le hOG e f hr]
    have hinv_id : 𝒢.IsIdentity (𝒢.inv e) := by rw [𝒢.inv_eq_of_isIdentity he]; exact he
    have hx : hOG.restrict (𝒢.inv e) (𝒢.ran h) (𝒢.isIdentity_ran h)
        (by rw [𝒢.dom_inv]; exact hr) = 𝒢.ran h :=
      hOG.restrict_of_isIdentity hinv_id (𝒢.isIdentity_ran h) _
    have hcomp_ran : 𝒢.Comp (𝒢.ran h) h := 𝒢.comp_iff_dom_eq_ran.mpr (𝒢.dom_ran h)
    have hcongr : 𝒢.mul (hOG.restrict (𝒢.inv e) (𝒢.ran h) (𝒢.isIdentity_ran h)
        (by rw [𝒢.dom_inv]; exact hr)) h
        (𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)) =
        𝒢.mul (𝒢.ran h) h hcomp_ran := by
      congr 1
    rw [hcongr, 𝒢.mul_ran h hcomp_ran]
  · rw [ambientActVal_of_not_le hOG e f hr]
    refine (hf h ?_).symm
    rwa [𝒢.ran_inv, 𝒢.dom_eq_of_isIdentity he, ← 𝒢.ran_eq_of_isIdentity he]

lemma ambientActVal_inv_apply (g : G) {f : G → A} (hf : f ∈ ambientCarrier 𝒢 A (𝒢.inv g)) :
    ambientActVal hOG (𝒢.inv g) (ambientActVal hOG g f) = f := by
  ext h
  by_cases hr : 𝒢.ran h ≤ 𝒢.ran (𝒢.inv g)
  · have hr' : 𝒢.ran h ≤ 𝒢.dom g := by rwa [𝒢.ran_inv] at hr
    let y := hOG.restrict g (𝒢.ran h) (𝒢.isIdentity_ran h) hr'
    have hyh : 𝒢.Comp y h :=
      𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict g (𝒢.ran h) (𝒢.isIdentity_ran h) hr')
    have hran_yh : 𝒢.ran (𝒢.mul y h hyh) ≤ 𝒢.ran g := by
      rw [𝒢.ran_mul hyh]
      exact hOG.ran_mono (hOG.restrict_le g (𝒢.ran h) (𝒢.isIdentity_ran h) hr')
    let x := hOG.restrict (𝒢.inv g) (𝒢.ran (𝒢.mul y h hyh)) (𝒢.isIdentity_ran _)
      (by rw [𝒢.dom_inv]; exact hran_yh)
    have hxyh : 𝒢.Comp x (𝒢.mul y h hyh) :=
      𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
    have hx_eq : x = 𝒢.inv y :=
      (hOG.restrict_unique (𝒢.isIdentity_ran _) (by rw [𝒢.dom_inv]; exact hran_yh)
        (hOG.inv_mono (hOG.restrict_le g (𝒢.ran h) (𝒢.isIdentity_ran h) hr'))
        (by rw [𝒢.dom_inv, 𝒢.ran_mul hyh])).symm
    have hprod : 𝒢.mul x (𝒢.mul y h hyh) hxyh = h := by
      have h1 : 𝒢.Comp (𝒢.inv y) (𝒢.mul y h hyh) :=
        𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_inv, 𝒢.ran_mul hyh])
      have hcongr : 𝒢.mul x (𝒢.mul y h hyh) hxyh = 𝒢.mul (𝒢.inv y) (𝒢.mul y h hyh) h1 := by
        congr 1
      have hiy : 𝒢.Comp (𝒢.inv y) y := 𝒢.comp_iff_dom_eq_ran.mpr (𝒢.dom_inv y)
      have hdyh : 𝒢.Comp (𝒢.mul (𝒢.inv y) y hiy) h :=
        𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_mul hiy, hOG.dom_restrict])
      have hrh : 𝒢.Comp (𝒢.ran h) h := 𝒢.comp_iff_dom_eq_ran.mpr (𝒢.dom_ran h)
      have hid_eq : 𝒢.mul (𝒢.inv y) y hiy = 𝒢.ran h :=
        (𝒢.mul_inv_self y hiy).trans (hOG.dom_restrict g (𝒢.ran h) (𝒢.isIdentity_ran h) hr')
      have hcongr2 : 𝒢.mul (𝒢.mul (𝒢.inv y) y hiy) h hdyh = 𝒢.mul (𝒢.ran h) h hrh := by
        congr 1
      exact hcongr.trans ((𝒢.mul_assoc hiy hyh).trans (hcongr2.trans (𝒢.mul_ran h hrh)))
    rw [ambientActVal_of_le hOG (𝒢.inv g) _ hr]
    have hmul_y : 𝒢.mul (hOG.restrict (𝒢.inv (𝒢.inv g)) (𝒢.ran h) (𝒢.isIdentity_ran h)
        (by rw [𝒢.dom_inv]; exact hr)) h
        (𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)) = 𝒢.mul y h hyh := by
      congr 1
      congr 1
      exact 𝒢.inv_inv g
    rw [hmul_y, ambientActVal_of_le hOG g f hran_yh]
    change f (𝒢.mul x (𝒢.mul y h hyh) hxyh) = f h
    rw [hprod]
  · rw [ambientActVal_of_not_le hOG (𝒢.inv g) _ hr, hf h hr]

lemma ambientActVal_mul_apply {g k : G} (hgk : 𝒢.Comp g k) (f : G → A) :
    ambientActVal hOG g (ambientActVal hOG k f) = ambientActVal hOG (𝒢.mul g k hgk) f := by
  ext h
  by_cases hr : 𝒢.ran h ≤ 𝒢.ran (𝒢.mul g k hgk)
  · have hrg : 𝒢.ran h ≤ 𝒢.ran g := by rwa [𝒢.ran_mul hgk] at hr
    let y := hOG.restrict (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) (by rw [𝒢.dom_inv]; exact hrg)
    have hyh : 𝒢.Comp y h := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
    have hrk : 𝒢.ran (𝒢.mul y h hyh) ≤ 𝒢.ran k := by
      rw [𝒢.ran_mul hyh, ← 𝒢.comp_iff_dom_eq_ran.mp hgk, ← 𝒢.ran_inv]
      exact hOG.ran_mono (hOG.restrict_le (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) _)
    let x := hOG.restrict (𝒢.inv k) (𝒢.ran (𝒢.mul y h hyh)) (𝒢.isIdentity_ran _)
      (by rw [𝒢.dom_inv]; exact hrk)
    have hxyh : 𝒢.Comp x (𝒢.mul y h hyh) :=
      𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
    let z := hOG.restrict (𝒢.inv (𝒢.mul g k hgk)) (𝒢.ran h) (𝒢.isIdentity_ran h)
      (by rw [𝒢.dom_inv]; exact hr)
    have hzh : 𝒢.Comp z h := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
    have hxy : 𝒢.Comp x y :=
      𝒢.comp_iff_dom_eq_ran.mpr ((hOG.dom_restrict _ _ _ _).trans (𝒢.ran_mul hyh))
    have hz_eq : z = 𝒢.mul x y hxy := by
      refine (hOG.restrict_unique (𝒢.isIdentity_ran h) (by rw [𝒢.dom_inv]; exact hr) ?_ ?_).symm
      · rw [𝒢.inv_mul hgk]
        exact hOG.mul_mono hxy (𝒢.comp_inv_iff.mpr hgk)
          (hOG.restrict_le (𝒢.inv k) _ _ _) (hOG.restrict_le (𝒢.inv g) _ _ _)
      · rw [𝒢.dom_mul hxy, hOG.dom_restrict]
    have hprod : 𝒢.mul x (𝒢.mul y h hyh) hxyh = 𝒢.mul z h hzh := by
      have hcongr : 𝒢.mul (𝒢.mul x y hxy) h (𝒢.comp_mul_left hxy hyh) = 𝒢.mul z h hzh := by
        congr 1
        exact hz_eq.symm
      exact (𝒢.mul_assoc hxy hyh).trans hcongr
    rw [ambientActVal_of_le hOG g _ hrg]
    change ambientActVal hOG k f (𝒢.mul y h hyh) = _
    rw [ambientActVal_of_le hOG k f hrk, ambientActVal_of_le hOG (𝒢.mul g k hgk) f hr]
    change f (𝒢.mul x (𝒢.mul y h hyh) hxyh) = f (𝒢.mul z h hzh)
    rw [hprod]
  · have nhrg : ¬(𝒢.ran h ≤ 𝒢.ran g) := by rwa [𝒢.ran_mul hgk] at hr
    rw [ambientActVal_of_not_le hOG g _ nhrg, ambientActVal_of_not_le hOG (𝒢.mul g k hgk) _ hr]

lemma ambientActVal_eq_of_le {k g : G} (hkg : k ≤ g) {f : G → A}
    (hf : f ∈ ambientCarrier 𝒢 A (𝒢.inv k)) :
    ambientActVal hOG k f = ambientActVal hOG g f := by
  ext h
  by_cases hrk : 𝒢.ran h ≤ 𝒢.ran k
  · have hrg : 𝒢.ran h ≤ 𝒢.ran g := hrk.trans (hOG.ran_mono hkg)
    let xk := hOG.restrict (𝒢.inv k) (𝒢.ran h) (𝒢.isIdentity_ran h) (by rw [𝒢.dom_inv]; exact hrk)
    let xg := hOG.restrict (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) (by rw [𝒢.dom_inv]; exact hrg)
    have hxk_xg : xk = xg :=
      hOG.restrict_unique (𝒢.isIdentity_ran h) (by rw [𝒢.dom_inv]; exact hrg)
        ((hOG.restrict_le (𝒢.inv k) _ _ _).trans (hOG.inv_mono hkg))
        (hOG.dom_restrict _ _ _ _)
    rw [ambientActVal_of_le hOG k f hrk, ambientActVal_of_le hOG g f hrg]
    change f (𝒢.mul xk h _) = f (𝒢.mul xg h _)
    congr 2
  · rw [ambientActVal_of_not_le hOG k f hrk]
    by_cases hrg : 𝒢.ran h ≤ 𝒢.ran g
    · let xg := hOG.restrict (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h)
        (by rw [𝒢.dom_inv]; exact hrg)
      have hxh : 𝒢.Comp xg h := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
      rw [ambientActVal_of_le hOG g f hrg]
      change 0 = f (𝒢.mul xg h hxh)
      refine (hf (𝒢.mul xg h hxh) ?_).symm
      rw [𝒢.ran_mul hxh, 𝒢.ran_inv]
      intro hle
      let y := hOG.restrict k (𝒢.ran xg) (𝒢.isIdentity_ran xg) hle
      have hy_le_g : y ≤ g :=
        (hOG.restrict_le k (𝒢.ran xg) (𝒢.isIdentity_ran xg) hle).trans hkg
      have hinv_xg_le_g : 𝒢.inv xg ≤ g := by
        rw [← 𝒢.inv_inv g]
        exact hOG.inv_mono (hOG.restrict_le (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) _)
      have hinv_eq_y : 𝒢.inv xg = y := by
        have hdom_xg : 𝒢.ran xg ≤ 𝒢.dom g := by
          rw [← 𝒢.dom_inv xg]
          exact hOG.dom_mono hinv_xg_le_g
        have h1 : 𝒢.inv xg = hOG.restrict g (𝒢.ran xg) (𝒢.isIdentity_ran xg) hdom_xg :=
          hOG.restrict_unique (𝒢.isIdentity_ran xg) hdom_xg hinv_xg_le_g (𝒢.dom_inv xg)
        have h2 : y = hOG.restrict g (𝒢.ran xg) (𝒢.isIdentity_ran xg) hdom_xg :=
          hOG.restrict_unique (𝒢.isIdentity_ran xg) hdom_xg hy_le_g
            (hOG.dom_restrict k (𝒢.ran xg) (𝒢.isIdentity_ran xg) hle)
        exact h1.trans h2.symm
      apply hrk
      calc 𝒢.ran h = 𝒢.dom xg := (hOG.dom_restrict _ _ _ _).symm
        _ = 𝒢.ran (𝒢.inv xg) := (𝒢.ran_inv xg).symm
        _ = 𝒢.ran y := by rw [hinv_eq_y]
        _ ≤ 𝒢.ran k := hOG.ran_mono (hOG.restrict_le k _ _ _)
    · rw [ambientActVal_of_not_le hOG g f hrg]

end

end AmbientAction

/-! ### Canonical Embeddings $\varphi_e : A_e \to F_e$ and Subrings $B_g \subseteq F_g$ -/

section CanonicalConstruction

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
  (hOG : 𝒢.IsOrderedGroupoid) {A : Type v} [NonUnitalRing A]
  (α : PartialOrderedAction 𝒢 A) (hα : α.IsUnital)

lemma mul_unit_mem_carrier_self (a : A) (h : G) :
    a * α.unit hα h ∈ α.carrier h := by
  have h1 : a * α.unit hα h ∈ α.carrier (𝒢.ran h) :=
    (α.ran_ideal h (α.le_ran h (α.unit_mem hα h))).1
  have h2 : (a * α.unit hα h) * α.unit hα h ∈ α.carrier h :=
    (α.ideal_ran h h1 (α.unit_mem hα h)).1
  have heq : (a * α.unit hα h) * α.unit hα h = a * α.unit hα h := by
    rw [_root_.mul_assoc, α.unit_mul_of_mem hα (α.unit_mem hα h)]
  rwa [heq] at h2

/-- Canonical embedding function $\varphi_e : A_e \to (\mathcal{G} \to A)$ ($e \in \mathcal{G}_0$)
defined by $\varphi_e(a)(h) = \alpha_{h^{-1}}(a 1_h)$ if $r(h) = e$, and $0$ otherwise. -/
noncomputable def canonEmbFun (e : 𝒢.identities) (a : α.carrier e.1) (h : G) : A := by
  classical
  exact if _ : 𝒢.ran h = e.1 then
    α.actVal (𝒢.inv h) (a.1 * α.unit hα h)
      (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα a.1 h)
  else 0

lemma canonEmbFun_of_ran_eq (e : 𝒢.identities) (a : α.carrier e.1) {h : G}
    (hr : 𝒢.ran h = e.1) :
    canonEmbFun α hα e a h =
      α.actVal (𝒢.inv h) (a.1 * α.unit hα h)
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα a.1 h) := by
  unfold canonEmbFun; split_ifs; rfl

lemma canonEmbFun_of_ran_ne (e : 𝒢.identities) (a : α.carrier e.1) {h : G}
    (hr : 𝒢.ran h ≠ e.1) :
    canonEmbFun α hα e a h = 0 := by
  unfold canonEmbFun
  split_ifs with hreq
  · exact False.elim (hr hreq)
  · rfl

lemma canonEmbFun_mem_ambientCarrier (e : 𝒢.identities) (a : α.carrier e.1) :
    canonEmbFun α hα e a ∈ ambientCarrier 𝒢 A e.1 := by
  intro h nh
  refine canonEmbFun_of_ran_ne α hα e a (fun hreq ↦ nh ?_)
  rw [hreq, 𝒢.ran_eq_of_isIdentity e.2]

lemma canonEmbFun_apply_self (e : 𝒢.identities) (a : α.carrier e.1) :
    canonEmbFun α hα e a e.1 = a.1 := by
  rw [canonEmbFun_of_ran_eq α hα e a (𝒢.ran_eq_of_isIdentity e.2)]
  have hinv_id : 𝒢.IsIdentity (𝒢.inv e.1) := by
    rw [𝒢.inv_eq_of_isIdentity e.2]; exact e.2
  exact (α.actVal_id hinv_id _ _).trans (α.mul_unit_of_mem hα a.2)

lemma canonEmbFun_injective (e : 𝒢.identities) :
    Function.Injective (canonEmbFun α hα e) := by
  intro a b hab
  apply Subtype.ext
  have h1 := congrFun hab e.1
  rwa [canonEmbFun_apply_self, canonEmbFun_apply_self] at h1

/-- Non-unital ring homomorphism $\varphi_e : A_e \toₙ+* F_e$. -/
noncomputable def canonEmb (e : 𝒢.identities) : α.carrier e.1 →ₙ+* ambientCarrier 𝒢 A e.1 where
  toFun a := ⟨canonEmbFun α hα e a, canonEmbFun_mem_ambientCarrier α hα e a⟩
  map_zero' := by
    apply Subtype.ext; ext h
    change canonEmbFun α hα e 0 h = 0
    unfold canonEmbFun
    split_ifs <;> simp [α.actVal_zero]
  map_add' a b := by
    apply Subtype.ext; ext h
    change canonEmbFun α hα e (a + b) h = canonEmbFun α hα e a h + canonEmbFun α hα e b h
    unfold canonEmbFun
    split_ifs
    · have ha1 : a.1 * α.unit hα h ∈ α.carrier (𝒢.inv (𝒢.inv h)) := by
        rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα a.1 h
      have hb1 : b.1 * α.unit hα h ∈ α.carrier (𝒢.inv (𝒢.inv h)) := by
        rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα b.1 h
      have hsum : (a + b).1 * α.unit hα h = a.1 * α.unit hα h + b.1 * α.unit hα h :=
        _root_.add_mul a.1 b.1 (α.unit hα h)
      have hcongr := α.actVal_congr hsum
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα (a + b).1 h)
        ((α.carrier (𝒢.inv (𝒢.inv h))).add_mem ha1 hb1)
      exact hcongr.trans (α.actVal_add (𝒢.inv h) ha1 hb1)
    · exact (add_zero (0 : A)).symm
  map_mul' a b := by
    apply Subtype.ext; ext h
    change canonEmbFun α hα e (a * b) h = canonEmbFun α hα e a h * canonEmbFun α hα e b h
    unfold canonEmbFun
    split_ifs
    · have ha1 : a.1 * α.unit hα h ∈ α.carrier h := mul_unit_mem_carrier_self α hα a.1 h
      have hb1 : b.1 * α.unit hα h ∈ α.carrier h := mul_unit_mem_carrier_self α hα b.1 h
      have hu_cent : α.unit hα h * b.1 = b.1 * α.unit hα h :=
        (α.unit_central_idempotent hα h).2 b.1
      have hprod : (a.1 * α.unit hα h) * (b.1 * α.unit hα h) = (a.1 * b.1) * α.unit hα h := by
        calc (a.1 * α.unit hα h) * (b.1 * α.unit hα h)
            = a.1 * ((α.unit hα h * b.1) * α.unit hα h) := by simp only [_root_.mul_assoc]
          _ = a.1 * ((b.1 * α.unit hα h) * α.unit hα h) := by rw [hu_cent]
          _ = (a.1 * b.1) * α.unit hα h := by
              rw [_root_.mul_assoc b.1, α.unit_mul_of_mem hα (α.unit_mem hα h), _root_.mul_assoc]
      have hact_mul := α.actVal_mul (𝒢.inv h) (by rw [𝒢.inv_inv]; exact ha1)
        (by rw [𝒢.inv_inv]; exact hb1)
      have hcongr := α.actVal_congr hprod
        ((α.carrier (𝒢.inv (𝒢.inv h))).mul_mem (by rw [𝒢.inv_inv]; exact ha1)
          (by rw [𝒢.inv_inv]; exact hb1))
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα (a.1 * b.1) h)
      exact hcongr.symm.trans hact_mul
    · simp

lemma canonEmb_apply (e : 𝒢.identities) (a : α.carrier e.1) :
    (canonEmb α hα e a).1 = canonEmbFun α hα e a := by
  unfold canonEmb; rfl

lemma canonEmbFun_zero (e : 𝒢.identities) :
    canonEmbFun α hα e 0 = 0 := by
  rw [← canonEmb_apply α hα e 0, map_zero]
  rfl

lemma canonEmbFun_add (e : 𝒢.identities) (a b : α.carrier e.1) :
    canonEmbFun α hα e (a + b) = canonEmbFun α hα e a + canonEmbFun α hα e b := by
  rw [← canonEmb_apply α hα e (a + b), map_add]
  rfl

lemma canonEmbFun_neg (e : 𝒢.identities) (a : α.carrier e.1) :
    canonEmbFun α hα e (-a) = -canonEmbFun α hα e a := by
  rw [← canonEmb_apply α hα e (-a), map_neg]
  rfl

lemma canonEmbFun_mul (e : 𝒢.identities) (a b : α.carrier e.1) :
    canonEmbFun α hα e (a * b) = canonEmbFun α hα e a * canonEmbFun α hα e b := by
  rw [← canonEmb_apply α hα e (a * b), map_mul]
  rfl

lemma canonEmb_congr {e₁ e₂ : 𝒢.identities} (he : e₁ = e₂)
    {a : α.carrier e₁.1} {b : α.carrier e₂.1} (hab : a.1 = b.1) :
    (canonEmb α hα e₁ a).1 = (canonEmb α hα e₂ b).1 := by
  subst he
  have hsub : a = b := Subtype.ext hab
  subst hsub
  rfl

/-- Generator set $\{\gamma_h(\varphi_{d(h)}(d)) \mid r(h) \le r(g),\, d \in A_{d(h)}\}$ for
$B_g$. -/
def canonGenSet (g : G) : Set (G → A) :=
  {f : G → A | ∃ (h : G) (_ : 𝒢.ran h ≤ 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
    f = ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1}

/-- Canonical carrier subring $B_g \subseteq F_g$ generated by `canonGenSet g`. -/
noncomputable def canonCarrier (g : G) : NonUnitalSubring (G → A) :=
  NonUnitalSubring.closure (canonGenSet hOG α hα g)

lemma subset_canonCarrier {g h : G} (hr : 𝒢.ran h ≤ 𝒢.ran g) (d : α.carrier (𝒢.dom h)) :
    ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 ∈
      canonCarrier hOG α hα g :=
  NonUnitalSubring.subset_closure ⟨h, hr, d, rfl⟩

lemma canonCarrier_le_iff (g : G) (S : NonUnitalSubring (G → A)) :
    canonCarrier hOG α hα g ≤ S ↔
      ∀ (h : G), 𝒢.ran h ≤ 𝒢.ran g → ∀ (d : α.carrier (𝒢.dom h)),
        ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 ∈ S := by
  refine ⟨fun hS h hr d ↦ hS (subset_canonCarrier hOG α hα hr d), fun hS ↦ ?_⟩
  refine NonUnitalSubring.closure_le.mpr ?_
  rintro _ ⟨h, hr, d, rfl⟩
  exact hS h hr d

@[elab_as_elim]
lemma canonCarrier_induction (g : G)
    {p : (x : G → A) → x ∈ canonCarrier hOG α hα g → Prop}
    (mem : ∀ (h : G) (hr : 𝒢.ran h ≤ 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
      p _ (subset_canonCarrier hOG α hα hr d))
    (zero : p 0 (canonCarrier hOG α hα g).zero_mem)
    (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) ((canonCarrier hOG α hα g).add_mem hx hy))
    (neg : ∀ x hx, p x hx → p (-x) ((canonCarrier hOG α hα g).neg_mem hx))
    (mul : ∀ x y hx hy, p x hx → p y hy → p (x * y) ((canonCarrier hOG α hα g).mul_mem hx hy))
    {x : G → A} (hx : x ∈ canonCarrier hOG α hα g) : p x hx := by
  induction hx using NonUnitalSubring.closure_induction with
  | mem y hy =>
    obtain ⟨h, hr, d, rfl⟩ := hy
    exact mem h hr d
  | zero => exact zero
  | add u v hu hv ihu ihv => exact add u v hu hv ihu ihv
  | neg u hu ihu => exact neg u hu ihu
  | mul u v hu hv ihu ihv => exact mul u v hu hv ihu ihv

lemma canonCarrier_le_ambientCarrier (g : G) :
    canonCarrier hOG α hα g ≤ ambientCarrier 𝒢 A g := by
  refine NonUnitalSubring.closure_le.mpr ?_
  rintro _ ⟨h, hrg, d, rfl⟩ k nhk
  exact ambientActVal_of_not_le hOG h _ fun hkh ↦ nhk (hkh.trans hrg)

lemma canonCarrier_mono {k g : G} (hkg : k ≤ g) :
    canonCarrier hOG α hα k ≤ canonCarrier hOG α hα g := by
  refine NonUnitalSubring.closure_mono ?_
  rintro _ ⟨h, hrk, d, rfl⟩
  exact ⟨h, hrk.trans (hOG.ran_mono hkg), d, rfl⟩

lemma canonCarrier_eq_ran (g : G) :
    canonCarrier hOG α hα g = canonCarrier hOG α hα (𝒢.ran g) := by
  unfold canonCarrier canonGenSet
  simp only [𝒢.ran_ran]

lemma ambientActVal_mem_canonCarrier (g : G) {f : G → A}
    (hf : f ∈ canonCarrier hOG α hα (𝒢.inv g)) :
    ambientActVal hOG g f ∈ canonCarrier hOG α hα g := by
  induction hf using NonUnitalSubring.closure_induction with
  | mem x hx =>
    obtain ⟨h, hrh, d, rfl⟩ := hx
    have hrh' : 𝒢.ran h ≤ 𝒢.dom g := by rwa [𝒢.ran_inv] at hrh
    let g' := hOG.restrict g (𝒢.ran h) (𝒢.isIdentity_ran h) hrh'
    have hg'h : 𝒢.Comp g' h :=
      𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict g (𝒢.ran h) (𝒢.isIdentity_ran h) hrh')
    have hf_mem : ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 ∈
        ambientCarrier 𝒢 A (𝒢.inv g') := by
      intro k nhk
      apply ambientActVal_of_not_le hOG h
      intro hkh
      apply nhk
      rwa [𝒢.ran_inv, hOG.dom_restrict]
    have heq1 : ambientActVal hOG g
        (ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1) =
        ambientActVal hOG g'
          (ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1) :=
      (ambientActVal_eq_of_le hOG (hOG.restrict_le g (𝒢.ran h) (𝒢.isIdentity_ran h) hrh')
        hf_mem).symm
    have heq2 : ambientActVal hOG g'
        (ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1) =
        ambientActVal hOG (𝒢.mul g' h hg'h)
          (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 :=
      ambientActVal_mul_apply hOG hg'h _
    rw [heq1, heq2]
    refine NonUnitalSubring.subset_closure ?_
    have hran_le : 𝒢.ran (𝒢.mul g' h hg'h) ≤ 𝒢.ran g := by
      rw [𝒢.ran_mul hg'h]
      exact hOG.ran_mono (hOG.restrict_le g (𝒢.ran h) (𝒢.isIdentity_ran h) hrh')
    have hdom_val : 𝒢.dom h = 𝒢.dom (𝒢.mul g' h hg'h) := (𝒢.dom_mul hg'h).symm
    have hd_dom : d.1 ∈ α.carrier (𝒢.dom (𝒢.mul g' h hg'h)) := by rw [← hdom_val]; exact d.2
    have hdom_eq : (⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ : 𝒢.identities) =
        ⟨𝒢.dom (𝒢.mul g' h hg'h), 𝒢.isIdentity_dom _⟩ :=
      Subtype.ext hdom_val
    refine ⟨𝒢.mul g' h hg'h, hran_le, ⟨d.1, hd_dom⟩, ?_⟩
    exact congrArg (ambientActVal hOG (𝒢.mul g' h hg'h))
      (canonEmb_congr α hα hdom_eq (rfl : d.1 = (⟨d.1, hd_dom⟩ : α.carrier _).1))
  | zero => rw [ambientActVal_zero]; exact (canonCarrier hOG α hα g).zero_mem
  | add u v _ _ ihu ihv => rw [ambientActVal_add]; exact (canonCarrier hOG α hα g).add_mem ihu ihv
  | neg u _ ihu => rw [ambientActVal_neg]; exact (canonCarrier hOG α hα g).neg_mem ihu
  | mul u v _ _ ihu ihv => rw [ambientActVal_mul]; exact (canonCarrier hOG α hα g).mul_mem ihu ihv

lemma canonEmbFun_mem_canonCarrier (e : 𝒢.identities) (a : α.carrier e.1) :
    canonEmbFun α hα e a ∈ canonCarrier hOG α hα e.1 := by
  change (canonEmb α hα e a).1 ∈ canonCarrier hOG α hα e.1
  refine NonUnitalSubring.subset_closure ?_
  have hr : 𝒢.ran e.1 ≤ 𝒢.ran e.1 := le_rfl
  have hdom_val : 𝒢.dom e.1 = e.1 := 𝒢.dom_eq_of_isIdentity e.2
  have ha_dom : a.1 ∈ α.carrier (𝒢.dom e.1) := by rw [hdom_val]; exact a.2
  have hd_eq : (⟨𝒢.dom e.1, 𝒢.isIdentity_dom e.1⟩ : 𝒢.identities) = e :=
    Subtype.ext hdom_val
  have h1 : ambientActVal hOG e.1 (canonEmb α hα e a).1 = (canonEmb α hα e a).1 :=
    ambientActVal_id hOG e.2 (by rw [𝒢.inv_eq_of_isIdentity e.2]; exact (canonEmb α hα e a).2)
  refine ⟨e.1, hr, ⟨a.1, ha_dom⟩, ?_⟩
  rw [canonEmb_congr α hα hd_eq (rfl : (⟨a.1, ha_dom⟩ : α.carrier (𝒢.dom e.1)).1 = a.1)]
  exact h1.symm

private lemma actVal_congr_left (α : PartialOrderedAction 𝒢 A)
    {g₁ g₂ : G} (hg : g₁ = g₂) {a : A}
    (h₁ : a ∈ α.carrier (𝒢.inv g₁)) (h₂ : a ∈ α.carrier (𝒢.inv g₂)) :
    α.actVal g₁ a h₁ = α.actVal g₂ a h₂ := by
  subst hg; rfl

/-- Equivariance $\gamma_g(\varphi_{d(g)}(a)) = \varphi_{r(g)}(\alpha_g(a))$ for
$a \in A_{g^{-1}}$. -/
theorem canonEmb_equivariant (g : G) (a : A) (ha : a ∈ α.carrier (𝒢.inv g)) :
    ambientActVal hOG g (canonEmb α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ ⟨a, α.le_dom g ha⟩).1 =
      (canonEmb α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
        ⟨α.actVal g a ha, α.le_ran g (α.actVal_mem g a ha)⟩).1 := by
  ext h
  by_cases hreq : 𝒢.ran h = 𝒢.ran g
  · have hrle : 𝒢.ran h ≤ 𝒢.ran g := le_of_eq hreq
    let x := hOG.restrict (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) (by rw [𝒢.dom_inv]; exact hrle)
    have hx_eq : x = 𝒢.inv g :=
      (hOG.restrict_unique (𝒢.isIdentity_ran h) (by rw [𝒢.dom_inv]; exact hrle) le_rfl
        ((𝒢.dom_inv g).trans hreq.symm)).symm
    have hxh : 𝒢.Comp x h := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
    have hgh : 𝒢.Comp (𝒢.inv g) h := 𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv g).trans hreq.symm)
    have hmul_eq : 𝒢.mul x h hxh = 𝒢.mul (𝒢.inv g) h hgh := by congr 1
    have hlhs1 : ambientActVal hOG g
        (canonEmb α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ ⟨a, α.le_dom g ha⟩).1 h =
        canonEmbFun α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ ⟨a, α.le_dom g ha⟩
          (𝒢.mul (𝒢.inv g) h hgh) := by
      rw [ambientActVal_of_le hOG g _ hrle]
      change canonEmbFun α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ _ (𝒢.mul x h hxh) = _
      rw [hmul_eq]
    have hran_gh : 𝒢.ran (𝒢.mul (𝒢.inv g) h hgh) = 𝒢.dom g :=
      (𝒢.ran_mul hgh).trans (𝒢.ran_inv g)
    have hlhs2 : canonEmbFun α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ ⟨a, α.le_dom g ha⟩
        (𝒢.mul (𝒢.inv g) h hgh) =
        α.actVal (𝒢.inv (𝒢.mul (𝒢.inv g) h hgh)) (a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh))
          (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα a _) :=
      canonEmbFun_of_ran_eq α hα _ _ hran_gh
    have hrhs : (canonEmb α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
        ⟨α.actVal g a ha, α.le_ran g (α.actVal_mem g a ha)⟩).1 h =
        α.actVal (𝒢.inv h) (α.actVal g a ha * α.unit hα h)
          (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα _ h) :=
      canonEmbFun_of_ran_eq α hα _ _ hreq
    rw [hlhs1, hlhs2, hrhs]
    have hcomp_g_gh : 𝒢.Comp g (𝒢.mul (𝒢.inv g) h hgh) :=
      𝒢.comp_iff_dom_eq_ran.mpr hran_gh.symm
    have hprod_g_gh : 𝒢.mul g (𝒢.mul (𝒢.inv g) h hgh) hcomp_g_gh = h := by
      have hgg : 𝒢.Comp g (𝒢.inv g) := 𝒢.comp_iff_dom_eq_ran.mpr (𝒢.ran_inv g).symm
      have hrh : 𝒢.Comp (𝒢.ran g) h := 𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_ran g).trans hreq.symm)
      have hcongr : 𝒢.mul (𝒢.mul g (𝒢.inv g) hgg) h (𝒢.comp_mul_left hgg hgh) =
          𝒢.mul (𝒢.ran g) h hrh := by
        congr 1
        exact 𝒢.mul_self_inv g hgg
      have hrh2 : 𝒢.Comp (𝒢.ran h) h := 𝒢.comp_ran h
      have hcongr2 : 𝒢.mul (𝒢.ran g) h hrh = 𝒢.mul (𝒢.ran h) h hrh2 := by
        congr 1
        exact hreq.symm
      exact (𝒢.mul_assoc hgg hgh).trans (hcongr.trans (hcongr2.trans (𝒢.mul_ran h hrh2)))
    have hunit_rel := α.actVal_unit_mul_unit hα hcomp_g_gh
    rw [hprod_g_gh] at hunit_rel
    set u := α.unit hα (𝒢.inv g) * α.unit hα (𝒢.mul (𝒢.inv g) h hgh)
    have hu_inv : u ∈ α.carrier (𝒢.inv g) :=
      (α.ideal_ran (𝒢.inv g)
        (by rw [𝒢.ran_inv, ← hran_gh]; exact α.le_ran _ (α.unit_mem hα _))
        (α.unit_mem hα (𝒢.inv g))).2
    have hau_eq : a * u = a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh) := by
      calc a * (α.unit hα (𝒢.inv g) * α.unit hα (𝒢.mul (𝒢.inv g) h hgh))
          = (a * α.unit hα (𝒢.inv g)) * α.unit hα (𝒢.mul (𝒢.inv g) h hgh) :=
              (_root_.mul_assoc _ _ _).symm
        _ = a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh) := by rw [α.mul_unit_of_mem hα ha]
    have hact_au : α.actVal g (a * u) ((α.carrier (𝒢.inv g)).mul_mem ha hu_inv) =
        α.actVal g a ha * α.unit hα h := by
      calc α.actVal g (a * u) ((α.carrier (𝒢.inv g)).mul_mem ha hu_inv)
          = α.actVal g a ha * α.actVal g u hu_inv := α.actVal_mul g ha hu_inv
        _ = α.actVal g a ha * (α.unit hα g * α.unit hα h) := by rw [hunit_rel]
        _ = (α.actVal g a ha * α.unit hα g) * α.unit hα h := (_root_.mul_assoc _ _ _).symm
        _ = α.actVal g a ha * α.unit hα h := by rw [α.mul_unit_of_mem hα (α.actVal_mem g a ha)]
    have hmem_agh : a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh) ∈ α.carrier (𝒢.inv g) := by
      have h1 : α.unit hα (𝒢.mul (𝒢.inv g) h hgh) ∈ α.carrier (𝒢.ran (𝒢.inv g)) := by
        rw [𝒢.ran_inv, ← hran_gh]; exact α.le_ran _ (α.unit_mem hα _)
      exact (α.ideal_ran (𝒢.inv g) h1 ha).2
    have hact_gh : α.actVal g (a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh)) hmem_agh =
        α.actVal g a ha * α.unit hα h :=
      (α.actVal_congr hau_eq.symm _ _).trans hact_au
    have hcomp_inv : 𝒢.Comp (𝒢.inv h) g :=
      𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv h).trans hreq)
    have hinv_eq : 𝒢.inv (𝒢.mul (𝒢.inv g) h hgh) = 𝒢.mul (𝒢.inv h) g hcomp_inv := by
      rw [𝒢.inv_mul hgh]
      congr 1
      exact 𝒢.inv_inv g
    have hmem_mul_act :
        (α.act g ⟨a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh), hmem_agh⟩ : A) ∈
          α.carrier (𝒢.inv (𝒢.inv h)) := by
      rw [𝒢.inv_inv]
      change α.actVal g (a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh)) hmem_agh ∈ α.carrier h
      rw [hact_gh]
      exact mul_unit_mem_carrier_self α hα _ h
    have hmem_comp_inv : a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh) ∈
        α.carrier (𝒢.inv (𝒢.mul (𝒢.inv h) g hcomp_inv)) := by
      rw [← hinv_eq, 𝒢.inv_inv]
      exact mul_unit_mem_carrier_self α hα a _
    have hact_comp := α.act_comp hcomp_inv hmem_agh hmem_mul_act hmem_comp_inv
    have hcongr_out : α.actVal (𝒢.inv (𝒢.mul (𝒢.inv g) h hgh))
        (a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh))
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα a _) =
        α.actVal (𝒢.mul (𝒢.inv h) g hcomp_inv)
          (a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh)) hmem_comp_inv :=
      actVal_congr_left α hinv_eq _ _
    have hcongr_in : α.actVal (𝒢.inv h)
        (α.actVal g (a * α.unit hα (𝒢.mul (𝒢.inv g) h hgh)) hmem_agh) hmem_mul_act =
        α.actVal (𝒢.inv h) (α.actVal g a ha * α.unit hα h)
          (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα _ h) :=
      α.actVal_congr hact_gh _ _
    exact hcongr_out.trans (hact_comp.symm.trans hcongr_in)
  · change _ = canonEmbFun α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ _ h
    rw [canonEmbFun_of_ran_ne α hα _ _ hreq]
    by_cases hrle : 𝒢.ran h ≤ 𝒢.ran g
    · let x := hOG.restrict (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) (by rw [𝒢.dom_inv]; exact hrle)
      have hxh : 𝒢.Comp x h := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
      rw [ambientActVal_of_le hOG g _ hrle]
      refine canonEmbFun_of_ran_ne α hα _ _ fun hran_eq ↦ hreq ?_
      have hx_ran_le : 𝒢.ran x ≤ 𝒢.ran (𝒢.inv g) :=
        hOG.ran_mono (hOG.restrict_le (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) _)
      have hran_eq' : 𝒢.ran x = 𝒢.ran (𝒢.inv g) :=
        (𝒢.ran_mul hxh).symm.trans (hran_eq.trans (𝒢.ran_inv g).symm)
      have hc1 : x = hOG.corestrict (𝒢.inv g) (𝒢.ran x) (𝒢.isIdentity_ran x) hx_ran_le :=
        hOG.corestrict_unique (𝒢.isIdentity_ran x) hx_ran_le
          (hOG.restrict_le (𝒢.inv g) (𝒢.ran h) (𝒢.isIdentity_ran h) _) rfl
      have hc2 : 𝒢.inv g = hOG.corestrict (𝒢.inv g) (𝒢.ran x) (𝒢.isIdentity_ran x) hx_ran_le :=
        hOG.corestrict_unique (𝒢.isIdentity_ran x) hx_ran_le le_rfl hran_eq'.symm
      have hcorest : x = 𝒢.inv g := hc1.trans hc2.symm
      calc 𝒢.ran h = 𝒢.dom x := (hOG.dom_restrict (𝒢.inv g) (𝒢.ran h) _ _).symm
        _ = 𝒢.dom (𝒢.inv g) := by rw [hcorest]
        _ = 𝒢.ran g := 𝒢.dom_inv g
    · exact ambientActVal_of_not_le hOG g _ hrle

/-- Intersection recovery $\varphi_{r(g)}(A_g) = \varphi_{r(g)}(A_{r(g)}) \cap
\gamma_g(\varphi_{d(g)}(A_{d(g)}))$ for the canonical globalization. -/
theorem canonEmb_carrier (g : G) :
    Set.image (fun a : α.carrier (𝒢.ran g) ↦
        (⟨canonEmbFun α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a,
          canonEmbFun_mem_canonCarrier hOG α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a⟩ :
            canonCarrier hOG α hα (𝒢.ran g)))
      {a : α.carrier (𝒢.ran g) | a.1 ∈ α.carrier g} =
      Set.range (fun a : α.carrier (𝒢.ran g) ↦
        (⟨canonEmbFun α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a,
          canonEmbFun_mem_canonCarrier hOG α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a⟩ :
            canonCarrier hOG α hα (𝒢.ran g))) ∩
        {b : canonCarrier hOG α hα (𝒢.ran g) | ∃ d : α.carrier (𝒢.dom g),
          ambientActVal hOG g
            (canonEmb α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1 = b.1} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ⟨α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv ha),
      α.le_dom g (α.actVal_mem (𝒢.inv g) a.1 (α.mem_inv_inv ha))⟩, ?_⟩
    have heq := canonEmb_equivariant hOG α hα g
      (α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv ha)) (α.actVal_mem (𝒢.inv g) a.1 (α.mem_inv_inv ha))
    have hact_inv : α.actVal g (α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv ha))
        (α.actVal_mem (𝒢.inv g) a.1 (α.mem_inv_inv ha)) = a.1 :=
      α.actVal_actVal_inv g a.1 ha
    have hsub : (⟨α.actVal g (α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv ha))
          (α.actVal_mem (𝒢.inv g) a.1 (α.mem_inv_inv ha)),
          α.le_ran g (α.actVal_mem _ _ _)⟩ : α.carrier (𝒢.ran g)) = a := Subtype.ext hact_inv
    rw [hsub] at heq
    exact heq
  · rintro ⟨⟨a, rfl⟩, d, hd⟩
    refine ⟨a, ?_, rfl⟩
    have hat := congrFun hd (𝒢.ran g)
    have hrhs : canonEmbFun α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a (𝒢.ran g) = a.1 :=
      canonEmbFun_apply_self α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a
    let x := hOG.restrict (𝒢.inv g) (𝒢.ran (𝒢.ran g)) (𝒢.isIdentity_ran _)
      (by rw [𝒢.dom_inv, 𝒢.ran_ran])
    have hx_eq : x = 𝒢.inv g :=
      (hOG.restrict_unique (𝒢.isIdentity_ran _) (by rw [𝒢.dom_inv, 𝒢.ran_ran]) le_rfl
        ((𝒢.dom_inv g).trans (𝒢.ran_ran g).symm)).symm
    have hxr : 𝒢.Comp x (𝒢.ran g) := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
    have hmul_eq : 𝒢.mul x (𝒢.ran g) hxr = 𝒢.inv g := by
      have h2 : 𝒢.Comp (𝒢.inv g) (𝒢.dom (𝒢.inv g)) :=
        𝒢.comp_iff_dom_eq_ran.mpr (𝒢.ran_dom (𝒢.inv g)).symm
      have hcongr : 𝒢.mul x (𝒢.ran g) hxr = 𝒢.mul (𝒢.inv g) (𝒢.dom (𝒢.inv g)) h2 := by
        have hdom_inv_eq : 𝒢.ran g = 𝒢.dom (𝒢.inv g) := (𝒢.dom_inv g).symm
        generalize hy : 𝒢.dom (𝒢.inv g) = y at hdom_inv_eq h2
        subst hdom_inv_eq
        congr 1
      exact hcongr.trans (𝒢.mul_dom (𝒢.inv g) h2)
    have hlhs : ambientActVal hOG g
        (canonEmb α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1 (𝒢.ran g) =
        canonEmbFun α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d (𝒢.inv g) := by
      rw [ambientActVal_of_le hOG g _ (by rw [𝒢.ran_ran])]
      change canonEmbFun α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d (𝒢.mul x (𝒢.ran g) hxr) = _
      rw [hmul_eq]
    change _ = canonEmbFun α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a (𝒢.ran g) at hat
    rw [hlhs, hrhs, canonEmbFun_of_ran_eq α hα _ _ (𝒢.ran_inv g)] at hat
    change a.1 ∈ α.carrier g
    have hm := α.actVal_mem (𝒢.inv (𝒢.inv g)) (d.1 * α.unit hα (𝒢.inv g))
      (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 (𝒢.inv g))
    rw [hat] at hm
    rwa [𝒢.inv_inv] at hm

/-- Every generator $\gamma_h(\varphi_{d(h)}(d))$ vanishes outside $\{k \mid r(k) = r(h)\}$. -/
lemma ambientActVal_canonEmb_eq_zero_of_ran_ne (h : G) (d : α.carrier (𝒢.dom h))
    {k : G} (hrk : 𝒢.ran k ≠ 𝒢.ran h) :
    ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 k = 0 := by
  by_cases hrle : 𝒢.ran k ≤ 𝒢.ran h
  · let x := hOG.restrict (𝒢.inv h) (𝒢.ran k) (𝒢.isIdentity_ran k) (by rw [𝒢.dom_inv]; exact hrle)
    have hxh : 𝒢.Comp x k := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
    rw [ambientActVal_of_le hOG h _ hrle]
    refine canonEmbFun_of_ran_ne α hα _ _ fun hran_eq ↦ hrk ?_
    have hx_ran_le : 𝒢.ran x ≤ 𝒢.ran (𝒢.inv h) :=
      hOG.ran_mono (hOG.restrict_le (𝒢.inv h) (𝒢.ran k) (𝒢.isIdentity_ran k) _)
    have hran_eq' : 𝒢.ran x = 𝒢.ran (𝒢.inv h) :=
      (𝒢.ran_mul hxh).symm.trans (hran_eq.trans (𝒢.ran_inv h).symm)
    have hc1 : x = hOG.corestrict (𝒢.inv h) (𝒢.ran x) (𝒢.isIdentity_ran x) hx_ran_le :=
      hOG.corestrict_unique (𝒢.isIdentity_ran x) hx_ran_le
        (hOG.restrict_le (𝒢.inv h) (𝒢.ran k) (𝒢.isIdentity_ran k) _) rfl
    have hc2 : 𝒢.inv h = hOG.corestrict (𝒢.inv h) (𝒢.ran x) (𝒢.isIdentity_ran x) hx_ran_le :=
      hOG.corestrict_unique (𝒢.isIdentity_ran x) hx_ran_le le_rfl hran_eq'.symm
    have hcorest : x = 𝒢.inv h := hc1.trans hc2.symm
    calc 𝒢.ran k = 𝒢.dom x := (hOG.dom_restrict (𝒢.inv h) (𝒢.ran k) _ _).symm
      _ = 𝒢.dom (𝒢.inv h) := by rw [hcorest]
      _ = 𝒢.ran h := 𝒢.dom_inv h
  · exact ambientActVal_of_not_le hOG h _ hrle

/-- Local-unit generator $u_h = \gamma_h(\varphi_{d(h)}(1_{d(h)}))$ for $h \in \mathcal{G}$. -/
noncomputable def canonUnit (h : G) : G → A :=
  ambientActVal hOG h
    (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩
      ⟨α.unit hα (𝒢.dom h), α.unit_mem hα (𝒢.dom h)⟩).1

lemma canonUnit_apply_of_ran_eq (h : G) {k : G} (hrk : 𝒢.ran k = 𝒢.ran h) :
    canonUnit hOG α hα h k =
      α.unit hα (𝒢.mul (𝒢.inv k) h
        (𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv k).trans hrk))) := by
  have hrle : 𝒢.ran k ≤ 𝒢.ran h := le_of_eq hrk
  let x := hOG.restrict (𝒢.inv h) (𝒢.ran k) (𝒢.isIdentity_ran k) (by rw [𝒢.dom_inv]; exact hrle)
  have hx_eq : x = 𝒢.inv h :=
    (hOG.restrict_unique (𝒢.isIdentity_ran k) (by rw [𝒢.dom_inv]; exact hrle) le_rfl
      ((𝒢.dom_inv h).trans hrk.symm)).symm
  have hxh : 𝒢.Comp x k := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
  have hhk : 𝒢.Comp (𝒢.inv h) k := 𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv h).trans hrk.symm)
  have hmul_eq : 𝒢.mul x k hxh = 𝒢.mul (𝒢.inv h) k hhk := by congr 1
  have hlhs1 : canonUnit hOG α hα h k =
      canonEmbFun α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩
        ⟨α.unit hα (𝒢.dom h), α.unit_mem hα (𝒢.dom h)⟩ (𝒢.mul (𝒢.inv h) k hhk) := by
    unfold canonUnit
    rw [ambientActVal_of_le hOG h _ hrle]
    change canonEmbFun α hα _ _ (𝒢.mul x k hxh) = _
    rw [hmul_eq]
  have hran_hk : 𝒢.ran (𝒢.mul (𝒢.inv h) k hhk) = 𝒢.dom h :=
    (𝒢.ran_mul hhk).trans (𝒢.ran_inv h)
  rw [hlhs1, canonEmbFun_of_ran_eq α hα _ _ hran_hk]
  have hunit_prod : α.unit hα (𝒢.dom h) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk) =
      α.unit hα (𝒢.mul (𝒢.inv h) k hhk) := by
    refine α.unit_mul_of_mem hα ?_
    rw [← hran_hk]
    exact α.le_ran _ (α.unit_mem hα _)
  have hcomp_kh : 𝒢.Comp (𝒢.inv k) h :=
    𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv k).trans hrk)
  have hinv_eq : 𝒢.inv (𝒢.mul (𝒢.inv h) k hhk) = 𝒢.mul (𝒢.inv k) h hcomp_kh := by
    rw [𝒢.inv_mul hhk]; congr 1; exact 𝒢.inv_inv h
  have hcongr : α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
      (α.unit hα (𝒢.dom h) * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
      (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα _ _) =
      α.actVal (𝒢.mul (𝒢.inv k) h hcomp_kh)
        (α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
        (by rw [← hinv_eq, 𝒢.inv_inv]; exact α.unit_mem hα _) :=
    (α.actVal_congr hunit_prod _ (by rw [𝒢.inv_inv]; exact α.unit_mem hα _)).trans
      (actVal_congr_left α hinv_eq _ _)
  rw [hcongr]
  set m := 𝒢.mul (𝒢.inv k) h hcomp_kh
  have hm_inv : 𝒢.inv m = 𝒢.mul (𝒢.inv h) k hhk := by
    simp only [m, 𝒢.inv_mul hcomp_kh, 𝒢.inv_inv]
  set u := α.actVal m (α.unit hα (𝒢.inv m)) (α.unit_mem hα (𝒢.inv m))
  have hu_mem : u ∈ α.carrier m := α.actVal_mem _ _ _
  have hu_r : ∀ a ∈ α.carrier m, a * u = a := fun a ha ↦ by
    have hb_mem : α.actVal (𝒢.inv m) a (α.mem_inv_inv ha) ∈ α.carrier (𝒢.inv m) :=
      α.actVal_mem _ _ _
    have h2 : α.actVal (𝒢.inv m) a (α.mem_inv_inv ha) * α.unit hα (𝒢.inv m) =
        α.actVal (𝒢.inv m) a (α.mem_inv_inv ha) := α.mul_unit_of_mem hα hb_mem
    have hmul := α.actVal_mul m hb_mem (α.unit_mem hα (𝒢.inv m))
    exact (show a * u = α.actVal m (α.actVal (𝒢.inv m) a (α.mem_inv_inv ha)) hb_mem *
        α.actVal m (α.unit hα (𝒢.inv m)) (α.unit_mem hα (𝒢.inv m)) by
      rw [α.actVal_actVal_inv m a ha]).trans
      (hmul.symm.trans ((α.actVal_congr h2 _ hb_mem).trans (α.actVal_actVal_inv m a ha)))
  have hu_eq : α.actVal m (α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
      (by rw [← hm_inv]; exact α.unit_mem hα _) = u :=
    α.actVal_congr (by rw [hm_inv]) _ _
  rw [hu_eq]
  exact ((α.unit_spec hα m).2 u hu_mem).1.symm.trans (hu_r (α.unit hα m) (α.unit_mem hα m))

lemma canonUnit_mul_canonGen (h : G) (d : α.carrier (𝒢.dom h)) :
    canonUnit hOG α hα h *
      ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 =
      ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 := by
  ext k
  simp only [Pi.mul_apply]
  by_cases hrk : 𝒢.ran k = 𝒢.ran h
  · rw [canonUnit_apply_of_ran_eq hOG α hα h hrk]
    have hrle : 𝒢.ran k ≤ 𝒢.ran h := le_of_eq hrk
    let x := hOG.restrict (𝒢.inv h) (𝒢.ran k) (𝒢.isIdentity_ran k) (by rw [𝒢.dom_inv]; exact hrle)
    have hx_eq : x = 𝒢.inv h :=
      (hOG.restrict_unique (𝒢.isIdentity_ran k) (by rw [𝒢.dom_inv]; exact hrle) le_rfl
        ((𝒢.dom_inv h).trans hrk.symm)).symm
    have hxh : 𝒢.Comp x k := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict _ _ _ _)
    have hhk : 𝒢.Comp (𝒢.inv h) k := 𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv h).trans hrk.symm)
    have hmul_eq : 𝒢.mul x k hxh = 𝒢.mul (𝒢.inv h) k hhk := by congr 1
    have hrhs1 : ambientActVal hOG h
        (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 k =
        canonEmbFun α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d (𝒢.mul (𝒢.inv h) k hhk) := by
      rw [ambientActVal_of_le hOG h _ hrle]
      change canonEmbFun α hα _ _ (𝒢.mul x k hxh) = _
      rw [hmul_eq]
    have hran_hk : 𝒢.ran (𝒢.mul (𝒢.inv h) k hhk) = 𝒢.dom h :=
      (𝒢.ran_mul hhk).trans (𝒢.ran_inv h)
    rw [hrhs1, canonEmbFun_of_ran_eq α hα _ _ hran_hk]
    have hcomp_kh : 𝒢.Comp (𝒢.inv k) h :=
      𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv k).trans hrk)
    have hinv_eq : 𝒢.inv (𝒢.mul (𝒢.inv h) k hhk) = 𝒢.mul (𝒢.inv k) h hcomp_kh := by
      rw [𝒢.inv_mul hhk]; congr 1; exact 𝒢.inv_inv h
    have hmem_kh : α.actVal (𝒢.inv (𝒢.mul (𝒢.inv h) k hhk))
        (d.1 * α.unit hα (𝒢.mul (𝒢.inv h) k hhk))
        (by rw [𝒢.inv_inv]; exact mul_unit_mem_carrier_self α hα d.1 _) ∈
        α.carrier (𝒢.mul (𝒢.inv k) h hcomp_kh) := by
      rw [← hinv_eq]
      exact α.actVal_mem _ _ _
    exact α.unit_mul_of_mem hα hmem_kh
  · have h0 : ambientActVal hOG h
        (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 k = 0 :=
      ambientActVal_canonEmb_eq_zero_of_ran_ne hOG α hα h d hrk
    rw [h0, mul_zero]

lemma canonUnit_mem_canonCarrier (h : G) :
    canonUnit hOG α hα h ∈ canonCarrier hOG α hα h :=
  subset_canonCarrier hOG α hα le_rfl
    ⟨α.unit hα (𝒢.dom h), α.unit_mem hα (𝒢.dom h)⟩

lemma canonUnit_mul_self (h : G) :
    canonUnit hOG α hα h * canonUnit hOG α hα h = canonUnit hOG α hα h :=
  canonUnit_mul_canonGen hOG α hα h
    ⟨α.unit hα (𝒢.dom h), α.unit_mem hα (𝒢.dom h)⟩

lemma canonUnit_apply_of_ran_ne (h : G) {k : G} (hrk : 𝒢.ran k ≠ 𝒢.ran h) :
    canonUnit hOG α hα h k = 0 :=
  ambientActVal_canonEmb_eq_zero_of_ran_ne hOG α hα h _ hrk

end CanonicalConstruction

end Papers.arxiv_2402_16758
