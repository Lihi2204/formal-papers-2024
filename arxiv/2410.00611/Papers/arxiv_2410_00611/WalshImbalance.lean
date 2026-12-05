module

/-
Source paper attribution (adapted work):
  Title: The combinatorial structure and value distributions of plateaued functions
  Authors: Lukas Kölsch, Alexandr Polujan
  Source: https://arxiv.org/abs/2410.00611 (arXiv:2410.00611; DOI: 10.1007/s00145-026-09578-5)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/),
    copyright (c) 2026 the author(s), provided without warranties
    (https://creativecommons.org/licenses/by/4.0/legalcode).
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs;
    no endorsement by the original authors is implied. See Papers/arxiv-2410.00611/README.md.
-/

public import Papers.arxiv_2410_00611.Defs

import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Walsh Transforms, Parseval, Linearity, Plateauedness, Imbalance, and Almost Balancedness

Complex scalar and vectorial Walsh transforms, Parseval's identity, zero-frequency fiber sums,
linearity, bent/semi-bent/plateaued predicates, imbalance $\mathrm{Nb}_F$, imbalance defect
$\Xi(F)$, almost-balanced predicates, shift/isomorphism invariance, and concrete non-vacuity
witnesses on $\mathbb{F}_2^2$, corresponding to Sections 2 and 3 of Lukas Kölsch and Alexandr
Polujan, *The combinatorial structure and value distributions of plateaued functions*
(`arXiv:2410.00611`, `REVISION3_publication.tex`).

## Main declarations

* **Walsh transforms & Parseval**: `scalarWalshTransform`, `walshTransform`,
  `sum_normSq_scalarWalshTransform`, `sum_normSq_walshTransform`,
  `sum_walshTransform_zero_eq_card_mul`, `sum_walshTransform_zero_shift_eq_card_mul`.
* **Linearity & plateauedness**: `linearity`, `IsTPlateauedScalar`, `IsSemiBentScalar`,
  `IsBentScalar`, `IsTPlateaued`, `IsPlateaued`, `IsBentVectorial`, `bentComponentsFinset`.
* **Imbalance & almost balancedness**: `imbalance`, `imbalanceDefect`,
  `IsAlmostBalancedNeg`, `IsAlmostBalancedPos`, `IsAlmostBalanced`.
* **Invariance & witnesses**: shift/linear-isomorphism transport lemmas and concrete witnesses
  `vecSpace_two_two_almostBalanced_and_dToOne_witness`, `vecSpace_two_two_balanced_witness`,
  `vecSpace_two_two_bent_witness`.

## Source correspondence

* Section 2 (`\label{sec: 2}`): scalar and vectorial Walsh transforms, linearity $\mathcal{L}(F)$,
  bent/semi-bent/$t$-plateaued/plateaued functions (Definition 2.1).
* Section 3 (`\label{sec:walsh}`): zero-frequency sum `\label{eq:first}` and shifted sum,
  imbalance $\mathrm{Nb}_F$, imbalance defect $\Xi(F)$ (`\label{eq: defect}`), and almost-balanced
  functions `\label{def: AB}` (repaired to require $\beta \in \mathrm{im}(F)$).

## Formalization notes

* Definition `\label{def: AB}` states "there is a $\beta \in \mathbb{F}_p^m$ that achieves one of
  the bounds in (3.3) with equality", whereas (3.3) applies to $\beta$ with $|F^{-1}(\beta)| > 0$
  (i.e. $\beta \in \mathrm{im}(F)$); `IsAlmostBalancedNeg`, `IsAlmostBalancedPos`, and
  `IsAlmostBalanced` restrict $\beta \in \mathrm{im}(F)$ accordingly (counterexample formalized in
  `PreimageBounds.lean` and documented under `## Formalization Notes` in
  `Papers/arxiv-2410.00611/README.md`).
-/

public section

namespace Papers.arxiv_2410_00611

open Finset

section WalshAndPlateaued

private lemma neZero_p (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p

variable {p : ℕ} [Fact p.Prime]

/-- Scalar Walsh transform $W_f(a) = \sum_{x \in V} \zeta_p^{f(x) - \langle a, x \rangle}$. -/
noncomputable def scalarWalshTransform {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (f : V → ZMod p) (a : V) : ℂ :=
  ∑ x : V, ZMod.stdAddChar (f x - B a x)

lemma scalarWalshTransform_def {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (f : V → ZMod p) (a : V) :
    scalarWalshTransform (p := p) B f a = ∑ x : V, ZMod.stdAddChar (f x - B a x) := by rfl

/-- Evaluating `scalarWalshTransform` at $0$ gives $\sum_{x \in V} \zeta_p^{f(x)}$. -/
lemma scalarWalshTransform_zero {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (f : V → ZMod p) :
    scalarWalshTransform (p := p) B f 0 = ∑ x : V, ZMod.stdAddChar (f x) := by
  simp [scalarWalshTransform_def]

/-- Vectorial Walsh transform $W_F(b, a) = \sum_{x \in V} \zeta_p^{\langle b, F(x) \rangle -
\langle a, x \rangle}$. -/
noncomputable def walshTransform {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (b : W) (a : V) : ℂ :=
  scalarWalshTransform (p := p) BV (fun x ↦ BW b (F x)) a

lemma walshTransform_def {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (b : W) (a : V) :
    walshTransform (p := p) BV BW F b a = ∑ x : V, ZMod.stdAddChar (BW b (F x) - BV a x) := by rfl

/-- `walshTransform` equals `scalarWalshTransform` of the component $x \mapsto \langle b, F(x)
\rangle$. -/
lemma walshTransform_eq_scalarWalshTransform {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (b : W) (a : V) :
    walshTransform (p := p) BV BW F b a =
      scalarWalshTransform (p := p) BV (fun x ↦ BW b (F x)) a := by rfl

@[simp, grind =]
lemma walshTransform_zero_zero {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : walshTransform (p := p) BV BW F 0 0 = (Fintype.card V : ℂ) := by
  simp [walshTransform_def]

/-- Evaluating `walshTransform` at $b = 0$ via character orthogonality. -/
@[simp, grind =]
lemma walshTransform_zero_left {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [DecidableEq V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV : ∀ a : V, (∀ x : V, BV a x = 0) → a = 0)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (F : V → W) (a : V) :
    walshTransform (p := p) BV BW F 0 a = if a = 0 then (Fintype.card V : ℂ) else 0 := by
  have hneg : ∀ x : V, ZMod.stdAddChar (-BV a x) = ZMod.stdAddChar (BV (-a) x) := fun x ↦ by simp
  simp only [walshTransform_def, map_zero, LinearMap.zero_apply, zero_sub, hneg]
  rw [sum_stdAddChar_pairing BV hBV (-a)]
  by_cases ha : a = 0 <;> simp [ha]

/-- Complex conjugation of `ZMod.stdAddChar`. -/
lemma starRingEnd_stdAddChar (x : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar (N := p) x) = ZMod.stdAddChar (-x) := by
  have h0 : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]; exact (Fact.out : Nat.Prime p).pos
  rw [AddChar.starComp_apply h0, AddChar.inv_apply', AddChar.map_neg_eq_inv]

/-- Parseval's identity for `scalarWalshTransform`: $\sum_{a \in V} |W_f(a)|^2 = |V|^2$. -/
theorem sum_normSq_scalarWalshTransform {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0) (f : V → ZMod p) :
    (∑ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 2) = (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hC : ((∑ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card V : ℂ) ^ 2) := by
    simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp_rw [scalarWalshTransform_def, map_sum, starRingEnd_stdAddChar, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ x : V,
        (∑ a : V, ∑ y : V, ZMod.stdAddChar (-(f x - BV a x)) * ZMod.stdAddChar (f y - BV a y)) =
        ∑ y : V, ∑ a : V, ZMod.stdAddChar (-(f x - BV a x)) * ZMod.stdAddChar (f y - BV a y) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    have hterm : ∀ x y : V,
        (∑ a : V, ZMod.stdAddChar (-(f x - BV a x)) * ZMod.stdAddChar (f y - BV a y)) =
        ZMod.stdAddChar (f y - f x) * ∑ a : V, ZMod.stdAddChar (BV a (x - y)) := fun x y ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, (BV a).map_sub]
      congr 1; ring
    simp_rw [hterm, sum_stdAddChar_pairing_right BV hBV_right]
    simp only [sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_self, AddChar.map_zero_eq_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sq]
  exact_mod_cast hC

/-- Parseval's identity for `walshTransform`: $\sum_{a \in V} |W_F(b, a)|^2 = |V|^2$. -/
theorem sum_normSq_walshTransform {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (F : V → W) (b : W) :
    (∑ a : V, ‖walshTransform (p := p) BV BW F b a‖ ^ 2) = (Fintype.card V : ℝ) ^ 2 :=
  sum_normSq_scalarWalshTransform BV hBV_right (fun x ↦ BW b (F x))

/-- Zero-frequency character sum identity: $\sum_{b \in W} W_F(b, 0) = |W| \cdot |F^{-1}(0)|$. -/
theorem sum_walshTransform_zero_eq_card_mul {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    (∑ b : W, walshTransform (p := p) BV BW F b 0) =
      (Fintype.card W : ℂ) * (preimageCard F 0 : ℂ) := by
  simp only [walshTransform_def, map_zero, LinearMap.zero_apply, sub_zero]
  rw [Finset.sum_comm]
  simp_rw [sum_stdAddChar_pairing_right BW hBW_right]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm,
    preimageCard_eq_card_filter]

/-- Shifted zero-frequency sum identity:
$\sum_{b \in W} W_{F - \beta}(b, 0) = |W| \cdot |F^{-1}(\beta)|$. -/
theorem sum_walshTransform_zero_shift_eq_card_mul {V W : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W]
    [DecidableEq W] (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) (β : W) :
    (∑ b : W, walshTransform (p := p) BV BW (fun x ↦ F x - β) b 0) =
      (Fintype.card W : ℂ) * (preimageCard F β : ℂ) := by
  have hpre : preimageCard (fun x ↦ F x - β) 0 = preimageCard F β := by
    simp only [preimageCard_def, preimageFinset_def, sub_eq_zero]
  rw [← hpre]
  exact sum_walshTransform_zero_eq_card_mul BV BW hBW_right (fun x ↦ F x - β)

/-- Constant shift: $W_{F + c}(b, a) = \zeta_p^{\langle b, c \rangle} W_F(b, a)$. -/
lemma walshTransform_add_const {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (c : W) (b : W) (a : V) :
    walshTransform (p := p) BV BW (fun x ↦ F x + c) b a =
      ZMod.stdAddChar (BW b c) * walshTransform (p := p) BV BW F b a := by
  simp only [walshTransform_def, map_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← AddChar.map_add_eq_mul]; congr 1; ring

/-- Constant-shift norm invariance: `‖W_{F + c}(b, a)‖ = ‖W_F(b, a)‖`. -/
lemma norm_walshTransform_add_const {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (c : W) (b : W) (a : V) :
    ‖walshTransform (p := p) BV BW (fun x ↦ F x + c) b a‖ =
      ‖walshTransform (p := p) BV BW F b a‖ := by
  rw [walshTransform_add_const, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

/-- Domain shift: $W_{F(\cdot + u)}(b, a) = \zeta_p^{\langle a, u \rangle} W_F(b, a)$. -/
lemma walshTransform_comp_add {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (u : V) (b : W) (a : V) :
    walshTransform (p := p) BV BW (fun x ↦ F (x + u)) b a =
      ZMod.stdAddChar (BV a u) * walshTransform (p := p) BV BW F b a := by
  rw [walshTransform_def, walshTransform_def, Finset.mul_sum]
  refine Fintype.sum_bijective (· + u) (AddGroup.addRight_bijective u)
    (fun x ↦ ZMod.stdAddChar (BW b (F (x + u)) - BV a x))
    (fun y ↦ ZMod.stdAddChar (BV a u) * ZMod.stdAddChar (BW b (F y) - BV a y)) fun x ↦ ?_
  rw [← AddChar.map_add_eq_mul, (BV a).map_add]; congr 1; ring

/-- Domain-shift norm invariance: `‖W_{F(· + u)}(b, a)‖ = ‖W_F(b, a)‖`. -/
lemma norm_walshTransform_comp_add {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (u : V) (b : W) (a : V) :
    ‖walshTransform (p := p) BV BW (fun x ↦ F (x + u)) b a‖ =
      ‖walshTransform (p := p) BV BW F b a‖ := by
  rw [walshTransform_comp_add, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

/-- Transport of `walshTransform` along a pairing-compatible linear isomorphism. -/
lemma walshTransform_linearEquiv {V V' W W' : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup V'] [Module (ZMod p) V']
    [AddCommGroup W] [Module (ZMod p) W] [AddCommGroup W'] [Module (ZMod p) W']
    [Fintype V] [Fintype V']
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BV' : V' →ₗ[ZMod p] V' →ₗ[ZMod p] ZMod p)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (BW' : W' →ₗ[ZMod p] W' →ₗ[ZMod p] ZMod p)
    (eV : V' ≃ₗ[ZMod p] V) (eVadj : V' ≃ V) (hVadj : ∀ a x', BV (eVadj a) (eV x') = BV' a x')
    (eW : W ≃ₗ[ZMod p] W') (eWadj : W' ≃ W) (hWadj : ∀ b y, BW' b (eW y) = BW (eWadj b) y)
    (F : V → W) (b : W') (a : V') :
    walshTransform (p := p) BV' BW' (fun x' ↦ eW (F (eV x'))) b a =
      walshTransform (p := p) BV BW F (eWadj b) (eVadj a) := by
  simp only [walshTransform_def]
  refine Fintype.sum_bijective eV eV.bijective _ _ fun x' ↦ ?_
  rw [hWadj, hVadj]

/-- Linearity $\mathcal{L}(F) := \max_{b \ne 0, a \in V} |W_F(b, a)|$. -/
noncomputable def linearity {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : ℝ :=
  sSup {r : ℝ | ∃ b : W, b ≠ 0 ∧ ∃ a : V, r = ‖walshTransform (p := p) BV BW F b a‖}

lemma linearity_def {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    linearity (p := p) BV BW F =
      sSup {r : ℝ | ∃ b : W, b ≠ 0 ∧ ∃ a : V, r = ‖walshTransform (p := p) BV BW F b a‖} := by rfl

private lemma bddAbove_walshTransform_norm {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    BddAbove {r : ℝ | ∃ b : W, b ≠ 0 ∧ ∃ a : V, r = ‖walshTransform (p := p) BV BW F b a‖} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro r ⟨b', _, a', rfl⟩
  rw [walshTransform_def]
  calc
    ‖∑ x : V, ZMod.stdAddChar (BW b' (F x) - BV a' x)‖ ≤
        ∑ x : V, ‖ZMod.stdAddChar (BW b' (F x) - BV a' x)‖ := norm_sum_le _ _
    _ = (Fintype.card V : ℝ) := by simp [ZMod.stdAddChar_apply]

/-- Pointwise bound: for all $b \ne 0$ and $a \in V$, `‖W_F(b, a)‖ ≤ linearity F`. -/
lemma norm_walshTransform_le_linearity {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) {b : W} (hb : b ≠ 0) (a : V) :
    ‖walshTransform (p := p) BV BW F b a‖ ≤ linearity (p := p) BV BW F :=
  le_csSup (bddAbove_walshTransform_norm BV BW F) ⟨b, hb, a, rfl⟩

/-- Equivalence characterization for `linearity F ≤ M` when $W$ is nontrivial. -/
lemma linearity_le_iff {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Nontrivial W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (M : ℝ) :
    linearity (p := p) BV BW F ≤ M ↔
      ∀ b : W, b ≠ 0 → ∀ a : V, ‖walshTransform (p := p) BV BW F b a‖ ≤ M := by
  obtain ⟨b₀, hb₀⟩ := exists_ne (0 : W)
  have hne : {r : ℝ | ∃ b : W, b ≠ 0 ∧ ∃ a : V,
      r = ‖walshTransform (p := p) BV BW F b a‖}.Nonempty := ⟨_, b₀, hb₀, 0, rfl⟩
  refine ⟨fun h b hb a ↦ (le_csSup (bddAbove_walshTransform_norm BV BW F) ⟨b, hb, a, rfl⟩).trans h,
    fun h ↦ csSup_le hne ?_⟩
  rintro r ⟨b, hb, a, rfl⟩
  exact h b hb a

/-- A scalar function $f : V \to \mathbb{F}_p$ is **$t$-plateaued** if
$|W_f(a)|^2 \in \{0, |V| \cdot p^t\}$ for all $a \in V$. -/
def IsTPlateauedScalar {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (t : ℕ) (f : V → ZMod p) : Prop :=
  ∀ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 = 0 ∨
    ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 = (Fintype.card V : ℝ) * (p : ℝ) ^ t

@[simp, grind =]
lemma isTPlateauedScalar_iff {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (t : ℕ) (f : V → ZMod p) :
    IsTPlateauedScalar (p := p) BV t f ↔
      ∀ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 = 0 ∨
        ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 = (Fintype.card V : ℝ) * (p : ℝ) ^ t := by rfl

/-- Equivalence characterization of `IsTPlateauedScalar` via real exponentiation $p^{(n+t)/2}$. -/
lemma isTPlateauedScalar_iff_norm {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) {n : ℕ} (hcard : Fintype.card V = p ^ n)
    (t : ℕ) (f : V → ZMod p) :
    IsTPlateauedScalar (p := p) BV t f ↔
      ∀ a : V, ‖scalarWalshTransform (p := p) BV f a‖ = 0 ∨
        ‖scalarWalshTransform (p := p) BV f a‖ = (p : ℝ) ^ (((n + t : ℕ) : ℝ) / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hpow : (Fintype.card V : ℝ) * (p : ℝ) ^ t = (p : ℝ) ^ (n + t) := by
    rw [hcard, Nat.cast_pow, pow_add]
  have hsq : ((p : ℝ) ^ (((n + t : ℕ) : ℝ) / 2)) ^ 2 = (p : ℝ) ^ (n + t) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num; norm_cast
  refine forall_congr' fun a ↦ ⟨?_, ?_⟩
  · rintro (h0 | hamp)
    · exact Or.inl (sq_eq_zero_iff.mp h0)
    · right
      rw [hpow, ← hsq] at hamp
      have h1 : ‖scalarWalshTransform (p := p) BV f a‖ ≥ 0 := norm_nonneg _
      have h2 : (p : ℝ) ^ (((n + t : ℕ) : ℝ) / 2) ≥ 0 := Real.rpow_nonneg hp_pos.le _
      nlinarith
  · rintro (h0 | hamp)
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by rw [hamp, hsq, hpow])

/-- A scalar function $f$ on an $n$-dimensional $\mathbb{F}_p$-space $V$ ($|V| = p^n$) is
**semi-bent** if either $n$ is odd and $f$ is $1$-plateaued, or $p = 2$, $n$ is even, and $f$ is
$2$-plateaued. -/
def IsSemiBentScalar {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (n : ℕ) (f : V → ZMod p) : Prop :=
  Fintype.card V = p ^ n ∧
    ((Odd n ∧ IsTPlateauedScalar (p := p) BV 1 f) ∨
      (p = 2 ∧ Even n ∧ IsTPlateauedScalar (p := p) BV 2 f))

@[simp, grind =]
lemma isSemiBentScalar_iff {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (n : ℕ) (f : V → ZMod p) :
    IsSemiBentScalar (p := p) BV n f ↔
      Fintype.card V = p ^ n ∧
        ((Odd n ∧ IsTPlateauedScalar (p := p) BV 1 f) ∨
          (p = 2 ∧ Even n ∧ IsTPlateauedScalar (p := p) BV 2 f)) := by rfl

/-- Scalar bent function: $|W_f(a)|^2 = |V|$ for all $a \in V$. -/
def IsBentScalar {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (f : V → ZMod p) : Prop :=
  ∀ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 = (Fintype.card V : ℝ)

@[simp, grind =]
lemma isBentScalar_iff {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (f : V → ZMod p) :
    IsBentScalar (p := p) BV f ↔
      ∀ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 = (Fintype.card V : ℝ) := by rfl

/-- A scalar function is bent iff it is `0`-plateaued (for right-nondegenerate pairing). -/
lemma isBentScalar_iff_isTPlateauedScalar_zero {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0) (f : V → ZMod p) :
    IsBentScalar (p := p) BV f ↔ IsTPlateauedScalar (p := p) BV 0 f := by
  classical
  refine ⟨fun h a ↦ Or.inr (by simpa using h a), fun h a ↦ ?_⟩
  have hparse := sum_normSq_scalarWalshTransform (p := p) BV hBV_right f
  by_contra hne
  have ha0 : ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 = 0 := by
    rcases h a with h0 | h1
    · exact h0
    · simp only [pow_zero, mul_one] at h1; exact absurd h1 hne
  have hle : ∑ x : V, ‖scalarWalshTransform (p := p) BV f x‖ ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun x : V ↦ ‖scalarWalshTransform (p := p) BV f x‖ ^ 2) (Finset.mem_univ a)
    rw [ha0, zero_add] at hsplit
    rw [← hsplit]
    have hterm : ∀ x ∈ Finset.univ.erase a,
        ‖scalarWalshTransform (p := p) BV f x‖ ^ 2 ≤ (Fintype.card V : ℝ) := fun x _ ↦ by
      rcases h x with h0 | h1
      · rw [h0]; exact Nat.cast_nonneg _
      · simp only [pow_zero, mul_one] at h1; exact h1.le
    calc
      ∑ x ∈ Finset.univ.erase a, ‖scalarWalshTransform (p := p) BV f x‖ ^ 2 ≤
          ∑ _x ∈ Finset.univ.erase a, (Fintype.card V : ℝ) := Finset.sum_le_sum hterm
      _ = ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨a⟩), Nat.cast_one]
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  nlinarith

/-- Vectorial single-amplitude $t$-plateauedness: every nonzero component is $t$-plateaued. -/
def IsTPlateaued {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (t : ℕ) (F : V → W) : Prop :=
  ∀ b : W, b ≠ 0 → IsTPlateauedScalar (p := p) BV t (fun x ↦ BW b (F x))

lemma isTPlateaued_def {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (t : ℕ) (F : V → W) :
    IsTPlateaued (p := p) BV BW t F =
      ∀ b : W, b ≠ 0 → IsTPlateauedScalar (p := p) BV t (fun x ↦ BW b (F x)) := by rfl

/-- Characterization of `IsTPlateaued` directly in terms of `walshTransform`. -/
lemma isTPlateaued_iff {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (t : ℕ) (F : V → W) :
    IsTPlateaued (p := p) BV BW t F ↔
      ∀ b : W, b ≠ 0 → ∀ a : V, ‖walshTransform (p := p) BV BW F b a‖ ^ 2 = 0 ∨
        ‖walshTransform (p := p) BV BW F b a‖ ^ 2 = (Fintype.card V : ℝ) * (p : ℝ) ^ t := by rfl

/-- General vectorial plateauedness: every nonzero component is $s_b$-plateaued for some $s_b$. -/
def IsPlateaued {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : Prop :=
  ∀ b : W, b ≠ 0 → ∃ s : ℕ, IsTPlateauedScalar (p := p) BV s (fun x ↦ BW b (F x))

@[simp, grind =]
lemma isPlateaued_iff {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    IsPlateaued (p := p) BV BW F ↔
      ∀ b : W, b ≠ 0 → ∃ s : ℕ, IsTPlateauedScalar (p := p) BV s (fun x ↦ BW b (F x)) := by rfl

/-- A $t$-plateaued vectorial function is plateaued. -/
lemma IsTPlateaued.isPlateaued {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    {BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p} {BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p}
    {t : ℕ} {F : V → W} (hF : IsTPlateaued (p := p) BV BW t F) :
    IsPlateaued (p := p) BV BW F := fun b hb ↦ ⟨t, hF b hb⟩

/-- Uniqueness of the plateaued exponent $s$ for any scalar $s$-plateaued function over
$\mathbb{F}_p$. -/
theorem isTPlateauedScalar_unique {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {s₁ s₂ : ℕ} {f : V → ZMod p}
    (hf₁ : IsTPlateauedScalar (p := p) BV s₁ f)
    (hf₂ : IsTPlateauedScalar (p := p) BV s₂ f) : s₁ = s₂ := by
  have hparse := sum_normSq_scalarWalshTransform (p := p) BV hBV_right f
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hex : ∃ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 ≠ 0 := by
    by_contra! hall
    nlinarith [Finset.sum_eq_zero (s := Finset.univ) fun a _ ↦ hall a]
  obtain ⟨a, ha⟩ := hex
  have h₁ := ((isTPlateauedScalar_iff BV s₁ f).mp hf₁ a).resolve_left ha
  have h₂ := ((isTPlateauedScalar_iff BV s₂ f).mp hf₂ a).resolve_left ha
  exact Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt
    (by exact_mod_cast mul_left_cancel₀ hVpos.ne' (h₁.symm.trans h₂))

/-- On $|V| = p^n$, `IsPlateaued` over nonzero components $b \ne 0$ is equivalent to every
component $b \in W$ (including $b = 0$, which is $n$-plateaued) being plateaued. -/
theorem isPlateaued_iff_forall {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    {n : ℕ} (hV : Fintype.card V = p ^ n) (F : V → W) :
    IsPlateaued (p := p) BV BW F ↔
      ∀ b : W, ∃ s : ℕ, IsTPlateauedScalar (p := p) BV s (fun x ↦ BW b (F x)) := by
  classical
  refine ⟨fun h b ↦ ?_, fun h b _ ↦ h b⟩
  by_cases hb : b = 0
  · subst hb
    refine ⟨n, (isTPlateauedScalar_iff BV n _).mpr fun a ↦ ?_⟩
    have hsum : scalarWalshTransform (p := p) BV (fun x ↦ (BW 0) (F x)) a =
        ∑ x : V, ZMod.stdAddChar ((-BV a) x) := by
      rw [scalarWalshTransform_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    rw [hsum, sum_stdAddChar_linearMap (-BV a)]
    split_ifs
    · right
      rw [Complex.norm_natCast, hV, Nat.cast_pow]
      ring
    · left
      simp
  · exact h b hb

/-- Every affine map $A : V \to W$ on $|V| = p^n$ is $n$-plateaued. -/
theorem IsAffine.isTPlateaued {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    {n : ℕ} (hV : Fintype.card V = p ^ n) {A : V → W} (hA : IsAffine p A) :
    IsTPlateaued (p := p) BV BW n A := by
  classical
  obtain ⟨L, c, hAc⟩ := (isAffine_iff p A).mp hA
  rw [isTPlateaued_iff]
  intro b _ a
  let φ : V →ₗ[ZMod p] ZMod p := (BW b).comp L - BV a
  have hW : walshTransform (p := p) BV BW A b a =
      ZMod.stdAddChar (BW b c) * ∑ x : V, ZMod.stdAddChar (φ x) := by
    rw [walshTransform_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hAc x, (BW b).map_add, ← AddChar.map_add_eq_mul]
    congr 1
    change BW b (L x) + BW b c - BV a x = BW b c + (BW b (L x) - BV a x)
    ring
  have hunit : ‖ZMod.stdAddChar (BW b c)‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [hW, norm_mul, hunit, one_mul, sum_stdAddChar_linearMap φ]
  split_ifs
  · right
    rw [Complex.norm_natCast, hV, Nat.cast_pow]
    ring
  · left
    simp

/-- Every affine map $A : V \to W$ on $|V| = p^n$ is plateaued. -/
theorem IsAffine.isPlateaued {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    {n : ℕ} (hV : Fintype.card V = p ^ n) {A : V → W} (hA : IsAffine p A) :
    IsPlateaued (p := p) BV BW A :=
  (hA.isTPlateaued BV BW hV).isPlateaued

/-- Vectorial bent function: all nonzero components are bent. -/
def IsBentVectorial {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : Prop :=
  ∀ b : W, b ≠ 0 → IsBentScalar (p := p) BV (fun x ↦ BW b (F x))

@[simp, grind =]
lemma isBentVectorial_iff {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    IsBentVectorial (p := p) BV BW F ↔
      ∀ b : W, b ≠ 0 → IsBentScalar (p := p) BV (fun x ↦ BW b (F x)) := by rfl

/-- Every vectorial bent function is `0`-plateaued (for right-nondegenerate `BV`). -/
theorem IsBentVectorial.isTPlateaued_zero {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    {BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p}
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p} {F : V → W}
    (hF : IsBentVectorial (p := p) BV BW F) :
    IsTPlateaued (p := p) BV BW 0 F :=
  fun b hb ↦ (isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right _).mp (hF b hb)

/-- Every vectorial bent function is plateaued (for right-nondegenerate `BV`). -/
theorem IsBentVectorial.isPlateaued {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    {BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p}
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p} {F : V → W}
    (hF : IsBentVectorial (p := p) BV BW F) :
    IsPlateaued (p := p) BV BW F :=
  (hF.isTPlateaued_zero hBV_right).isPlateaued

/-- Finset of nonzero bent components $b \in W \setminus \{0\}$ of $F$. -/
noncomputable def bentComponentsFinset {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : Finset W := by
  classical
  exact (Finset.univ.erase (0 : W)).filter (fun b ↦ IsBentScalar (p := p) BV (fun x ↦ BW b (F x)))

@[simp, grind =]
lemma mem_bentComponentsFinset {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (b : W) :
    b ∈ bentComponentsFinset (p := p) BV BW F ↔
      b ≠ 0 ∧ IsBentScalar (p := p) BV (fun x ↦ BW b (F x)) := by
  classical simp [bentComponentsFinset]

/-- Imbalance $\mathrm{Nb}_F := \frac{1}{|W|} \sum_{b \in W \setminus \{0\}} |W_F(b, 0)|^2$. -/
noncomputable def imbalance {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : ℝ :=
  (∑ b ∈ Finset.univ.erase (0 : W), ‖walshTransform (p := p) BV BW F b 0‖ ^ 2) /
    (Fintype.card W : ℝ)

lemma imbalance_def {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    imbalance (p := p) BV BW F =
      (∑ b ∈ Finset.univ.erase (0 : W), ‖walshTransform (p := p) BV BW F b 0‖ ^ 2) /
        (Fintype.card W : ℝ) := by rfl

/-- `imbalance` is always nonnegative. -/
lemma imbalance_nonneg {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : 0 ≤ imbalance (p := p) BV BW F :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- `imbalance` is invariant under constant shifts $F \mapsto F + c$. -/
lemma imbalance_add_const {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (c : W) :
    imbalance (p := p) BV BW (fun x ↦ F x + c) = imbalance (p := p) BV BW F := by
  simp only [imbalance_def, norm_walshTransform_add_const]

/-- `imbalance` is invariant under domain shifts $x \mapsto F(x + u)$. -/
lemma imbalance_comp_add {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (u : V) :
    imbalance (p := p) BV BW (fun x ↦ F (x + u)) = imbalance (p := p) BV BW F := by
  simp only [imbalance_def, norm_walshTransform_comp_add]

/-- Imbalance defect $\Xi(F)$ measuring deviation of nonempty preimage sizes from
$|V| / |\mathrm{im}(F)|$. -/
noncomputable def imbalanceDefect {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : ℝ :=
  let k : ℝ := ((imageFinset F).card : ℝ)
  let nb : ℝ := imbalance (p := p) BV BW F
  let vCard : ℝ := (Fintype.card V : ℝ)
  let wCard : ℝ := (Fintype.card W : ℝ)
  Real.sqrt (((k - 1) * (k * nb - (vCard ^ 2 / wCard) * (wCard - k))) / k ^ 2)

lemma imbalanceDefect_def {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    imbalanceDefect (p := p) BV BW F =
      Real.sqrt (((((imageFinset F).card : ℝ) - 1) *
        (((imageFinset F).card : ℝ) * imbalance (p := p) BV BW F -
          ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
            ((Fintype.card W : ℝ) - ((imageFinset F).card : ℝ)))) /
        ((imageFinset F).card : ℝ) ^ 2) := by rfl

/-- `imbalanceDefect` is invariant under constant codomain shifts. -/
lemma imbalanceDefect_add_const {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (c : W) :
    imbalanceDefect (p := p) BV BW (fun x ↦ F x + c) = imbalanceDefect (p := p) BV BW F := by
  simp only [imbalanceDefect_def, card_imageFinset_add_const, imbalance_add_const]

/-- `imbalanceDefect` is invariant under domain shifts. -/
lemma imbalanceDefect_comp_add {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (u : V) :
    imbalanceDefect (p := p) BV BW (fun x ↦ F (x + u)) = imbalanceDefect (p := p) BV BW F := by
  simp only [imbalanceDefect_def, card_imageFinset_comp_add, imbalance_comp_add]

/-- When $F$ is surjective, $\Xi(F) = \sqrt{(1 - 1/|W|) \cdot \mathrm{Nb}_F}$. -/
lemma imbalanceDefect_of_surjective {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    {F : V → W} (hF : Function.Surjective F) :
    imbalanceDefect (p := p) BV BW F =
      Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F) := by
  have him : (imageFinset F).card = Fintype.card W := by
    rw [(surjective_iff_imageFinset_eq_univ F).mp hF, Finset.card_univ]
  rw [imbalanceDefect_def, him]
  by_cases hW : (Fintype.card W : ℝ) = 0
  · simp [imbalance_def, hW]
  · congr 1; field_simp [hW]; ring

/-- Almost balanced of type `(-)`: $\Xi(F) \ne 0$ and some $\beta \in \mathrm{im}(F)$ attains
$|V| / |\mathrm{im}(F)| - \Xi(F)$. -/
def IsAlmostBalancedNeg {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : Prop :=
  imbalanceDefect (p := p) BV BW F ≠ 0 ∧
    ∃ β ∈ imageFinset F, (preimageCard F β : ℝ) =
      (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) - imbalanceDefect (p := p) BV BW F

@[simp, grind =]
lemma isAlmostBalancedNeg_iff {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    IsAlmostBalancedNeg (p := p) BV BW F ↔
      imbalanceDefect (p := p) BV BW F ≠ 0 ∧
        ∃ β ∈ imageFinset F, (preimageCard F β : ℝ) =
          (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) -
            imbalanceDefect (p := p) BV BW F := by rfl

/-- Almost balanced of type `(+)`: $\Xi(F) \ne 0$ and some $\beta \in \mathrm{im}(F)$ attains
$|V| / |\mathrm{im}(F)| + \Xi(F)$. -/
def IsAlmostBalancedPos {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : Prop :=
  imbalanceDefect (p := p) BV BW F ≠ 0 ∧
    ∃ β ∈ imageFinset F, (preimageCard F β : ℝ) =
      (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) + imbalanceDefect (p := p) BV BW F

@[simp, grind =]
lemma isAlmostBalancedPos_iff {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    IsAlmostBalancedPos (p := p) BV BW F ↔
      imbalanceDefect (p := p) BV BW F ≠ 0 ∧
        ∃ β ∈ imageFinset F, (preimageCard F β : ℝ) =
          (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) +
            imbalanceDefect (p := p) BV BW F := by rfl

/-- Almost balanced function: either almost balanced of type `(-)` or of type `(+)`. -/
def IsAlmostBalanced {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) : Prop :=
  IsAlmostBalancedNeg (p := p) BV BW F ∨ IsAlmostBalancedPos (p := p) BV BW F

lemma isAlmostBalanced_def {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    IsAlmostBalanced (p := p) BV BW F =
      (IsAlmostBalancedNeg (p := p) BV BW F ∨ IsAlmostBalancedPos (p := p) BV BW F) := by rfl

/-- Equivalence characterization of `IsAlmostBalanced`. -/
lemma isAlmostBalanced_iff {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) :
    IsAlmostBalanced (p := p) BV BW F ↔
      imbalanceDefect (p := p) BV BW F ≠ 0 ∧
        ∃ β ∈ imageFinset F,
          (preimageCard F β : ℝ) =
            (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) -
              imbalanceDefect (p := p) BV BW F ∨
          (preimageCard F β : ℝ) =
            (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) +
              imbalanceDefect (p := p) BV BW F := by
  constructor
  · rintro (⟨h0, β, hβ, heq⟩ | ⟨h0, β, hβ, heq⟩)
    · exact ⟨h0, β, hβ, Or.inl heq⟩
    · exact ⟨h0, β, hβ, Or.inr heq⟩
  · rintro ⟨h0, β, hβ, heq | heq⟩
    · exact Or.inl ⟨h0, β, hβ, heq⟩
    · exact Or.inr ⟨h0, β, hβ, heq⟩

/-- Shift invariance of `IsTPlateaued` under domain and codomain shifts. -/
lemma isTPlateaued_shift {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (t : ℕ) (F : V → W) (u : V) (c : W) :
    IsTPlateaued (p := p) BV BW t (fun x ↦ F (x + u) + c) ↔
      IsTPlateaued (p := p) BV BW t F := by
  simp only [isTPlateaued_iff, norm_walshTransform_add_const, norm_walshTransform_comp_add]

/-- Shift invariance of `IsPlateaued` under domain and codomain shifts. -/
lemma isPlateaued_shift {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (u : V) (c : W) :
    IsPlateaued (p := p) BV BW (fun x ↦ F (x + u) + c) ↔
      IsPlateaued (p := p) BV BW F := by
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ exists_congr fun s ↦ ?_
  simp only [isTPlateauedScalar_iff, ← walshTransform_eq_scalarWalshTransform,
    norm_walshTransform_add_const, norm_walshTransform_comp_add]

/-- Shift invariance of `bentComponentsFinset` under domain and codomain shifts. -/
lemma bentComponentsFinset_shift {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (u : V) (c : W) :
    bentComponentsFinset (p := p) BV BW (fun x ↦ F (x + u) + c) =
      bentComponentsFinset (p := p) BV BW F := by
  ext b
  simp only [mem_bentComponentsFinset, isBentScalar_iff, ← walshTransform_eq_scalarWalshTransform,
    norm_walshTransform_add_const, norm_walshTransform_comp_add]

/-- Shift invariance of `linearity` under domain and codomain shifts. -/
lemma linearity_shift {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (u : V) (c : W) :
    linearity (p := p) BV BW (fun x ↦ F (x + u) + c) = linearity (p := p) BV BW F := by
  simp only [linearity_def, norm_walshTransform_add_const, norm_walshTransform_comp_add]

/-- Shift invariance of `IsAlmostBalanced` under constant codomain shift. -/
lemma isAlmostBalanced_add_const {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (F : V → W) (c : W) :
    IsAlmostBalanced (p := p) BV BW (fun x ↦ F x + c) ↔
      IsAlmostBalanced (p := p) BV BW F := by
  simp only [isAlmostBalanced_iff, imbalanceDefect_add_const, card_imageFinset_add_const]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨β, hβ, heq⟩
    refine ⟨β - c, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := (mem_imageFinset _ β).mp hβ
      exact (mem_imageFinset F (β - c)).mpr ⟨x, eq_sub_iff_add_eq.mpr hx⟩
    · rwa [preimageCard_add_const] at heq
  · rintro ⟨β, hβ, heq⟩
    refine ⟨β + c, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := (mem_imageFinset F β).mp hβ
      exact (mem_imageFinset _ (β + c)).mpr ⟨x, by simp [hx]⟩
    · rwa [preimageCard_add_const, add_sub_cancel_right]

end WalshAndPlateaued

/-! ### Non-Vacuity Witnesses on `VecSpace 2 2` -/

section Witnesses

private lemma stdAddChar_two_eq_ite (z : ZMod 2) :
    ZMod.stdAddChar (N := 2) z = if z = 0 then (1 : ℂ) else -1 := by
  have hz : z = 0 ∨ z = 1 := by revert z; decide
  rcases hz with rfl | rfl
  · simp
  · simp only [one_ne_zero, ↓reduceIte]
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ↑(1 : ℤ) / ↑(2 : ℕ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]

private lemma card_vecSpace_two_two : Fintype.card (VecSpace 2 2) = 4 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num

/-- Explicit $3$-to-$1$ almost-balanced witness on $\mathbb{F}_2^2 \to \mathbb{F}_2^2$. -/
def almostBalancedExampleF (x : VecSpace 2 2) : VecSpace 2 2 :=
  if x = 0 then 0 else fun _ ↦ 1

/-- Explicit balanced affine permutation on $\mathbb{F}_2^2 \to \mathbb{F}_2^2$. -/
def balancedAffineF (x : VecSpace 2 2) : VecSpace 2 2 := ![x 0 + x 1, x 0]

/-- Explicit planar vectorial bent function on $\mathbb{F}_2^2 \to \mathbb{F}_2^1$. -/
def bentVec21F (x : VecSpace 2 2) : VecSpace 2 1 := ![x 0 * x 1]

/-- Witness on $\mathbb{F}_2^2 \to \mathbb{F}_2^2$: `almostBalancedExampleF` has image size $2$,
imbalance $6$, defect $1$, and satisfies `IsDToOne 3` and `IsAlmostBalanced`. -/
theorem vecSpace_two_two_almostBalanced_and_dToOne_witness :
    (imageFinset almostBalancedExampleF).card = 2 ∧
      preimageCard almostBalancedExampleF 0 = 1 ∧
      IsDToOne 3 almostBalancedExampleF ∧
      imbalance (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2) almostBalancedExampleF = 6 ∧
      imbalanceDefect (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
        almostBalancedExampleF = 1 ∧
      IsAlmostBalanced (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
        almostBalancedExampleF := by
  have hne01 : (0 : VecSpace 2 2) ≠ fun _ ↦ 1 := by decide
  have him : imageFinset almostBalancedExampleF = {0, fun _ ↦ 1} := by
    ext y
    simp only [mem_imageFinset, almostBalancedExampleF, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ ↦ by by_cases h : x = 0 <;> simp [h] at hx <;> simp [hx],
      fun h ↦ h.elim (fun hy ↦ ⟨0, by simp [hy]⟩)
        (fun hy ↦ ⟨fun _ ↦ 1, by simp [hy, hne01.symm]⟩)⟩
  have hcard_im : (imageFinset almostBalancedExampleF).card = 2 := by
    rw [him, Finset.card_pair hne01]
  have hpre0 : preimageCard almostBalancedExampleF 0 = 1 := by
    rw [preimageCard_eq_card_filter]; decide
  have hpre1 : preimageCard almostBalancedExampleF (fun _ ↦ 1) = 3 := by
    rw [preimageCard_eq_card_filter]; decide
  have hdto1 : IsDToOne 3 almostBalancedExampleF := by
    rw [isDToOne_def]
    refine ⟨by decide, 0, ⟨hpre0, fun β hβ ↦ ?_⟩, ?_⟩
    · by_cases hβ1 : β = fun _ ↦ 1
      · exact Or.inr (by rw [hβ1, hpre1])
      · exact Or.inl (preimageCard_eq_zero_of_notMem_imageFinset (by simp [him, hβ, hβ1]))
    · intro β hβ
      have h1 : preimageCard almostBalancedExampleF β = 1 := hβ.1
      rw [preimageCard_eq_card_filter] at h1
      clear hβ
      revert β h1; decide
  have hW : ∀ b : VecSpace 2 2, walshTransform (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
        almostBalancedExampleF b 0 =
        1 + 3 * if vecDotPairing 2 2 b (fun _ ↦ 1) = 0 then (1 : ℂ) else -1 := by
    intro b
    rw [walshTransform_def, ← Finset.add_sum_erase Finset.univ
      (fun x ↦ ZMod.stdAddChar (vecDotPairing 2 2 b (almostBalancedExampleF x) -
        vecDotPairing 2 2 0 x)) (Finset.mem_univ 0)]
    have hfst : almostBalancedExampleF 0 = 0 := by simp [almostBalancedExampleF]
    rw [hfst, map_zero, map_zero, sub_zero, AddChar.map_zero_eq_one]
    have hrest : ∀ x ∈ (Finset.univ : Finset (VecSpace 2 2)).erase 0,
        ZMod.stdAddChar (vecDotPairing 2 2 b (almostBalancedExampleF x) -
          vecDotPairing 2 2 0 x) =
        ZMod.stdAddChar (vecDotPairing 2 2 b (fun _ ↦ 1)) := fun x hx ↦ by
      simp [almostBalancedExampleF, (Finset.mem_erase.mp hx).1]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, card_vecSpace_two_two, stdAddChar_two_eq_ite]
    norm_num
  have himb : imbalance (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
      almostBalancedExampleF = 6 := by
    rw [imbalance_def]
    have h_erase : Finset.univ.erase (0 : VecSpace 2 2) = {fun _ ↦ 1, ![1, 0], ![0, 1]} := by decide
    have hsum : (∑ b ∈ Finset.univ.erase (0 : VecSpace 2 2),
        ‖walshTransform (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
          almostBalancedExampleF b 0‖ ^ 2) = 24 := by
      rw [h_erase, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp_rw [hW]
      have hdot1 : vecDotPairing 2 2 (fun _ : Fin 2 ↦ (1 : ZMod 2)) (fun _ ↦ 1) = 0 := by
        rw [vecDotPairing_apply]; decide
      have hdot2 : vecDotPairing 2 2 ![1, 0] (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 1 := by
        rw [vecDotPairing_apply]; decide
      have hdot3 : vecDotPairing 2 2 ![0, 1] (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 1 := by
        rw [vecDotPairing_apply]; decide
      rw [hdot1, hdot2, hdot3]; norm_num
    rw [hsum, card_vecSpace_two_two]; norm_num
  have hdef : imbalanceDefect (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
      almostBalancedExampleF = 1 := by
    rw [imbalanceDefect_def, hcard_im, himb, card_vecSpace_two_two]; norm_num
  refine ⟨hcard_im, hpre0, hdto1, himb, hdef, Or.inl ⟨by rw [hdef]; norm_num, 0, ?_, ?_⟩⟩
  · rw [him]; simp
  · rw [hpre0, hcard_im, hdef, card_vecSpace_two_two]; norm_num

/-- Positive witness: `balancedAffineF` is affine, surjective, balanced, has imbalance `0`, and is
$2$-plateaued. -/
theorem vecSpace_two_two_balanced_witness :
    IsAffine 2 balancedAffineF ∧ Function.Surjective balancedAffineF ∧
      IsBalanced balancedAffineF ∧
      imbalance (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2) balancedAffineF = 0 ∧
      IsTPlateaued (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2) 2 balancedAffineF := by
  have haff : IsAffine 2 balancedAffineF := by
    rw [isAffine_iff]
    refine ⟨{ toFun := balancedAffineF
              map_add' := fun x y ↦ by revert x y; decide
              map_smul' := fun c x ↦ by revert c x; decide }, 0, fun x ↦ ?_⟩
    simp [LinearMap.coe_mk, AddHom.coe_mk]
  have hpre : ∀ β : VecSpace 2 2, preimageCard balancedAffineF β = 1 := fun β ↦ by
    rw [preimageCard_eq_card_filter]; revert β; decide
  have hbal : IsBalanced balancedAffineF :=
    (isBalanced_iff_mul balancedAffineF).mpr fun β ↦ by rw [hpre β]; decide
  have hsurj : Function.Surjective balancedAffineF := hbal.surjective
  have himb : imbalance (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2) balancedAffineF = 0 := by
    rw [imbalance_def]
    have h0 : ∀ b ∈ Finset.univ.erase (0 : VecSpace 2 2),
        walshTransform (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
          balancedAffineF b 0 = 0 := fun b hb ↦ by
      have hbi : Function.Bijective balancedAffineF :=
        (Fintype.bijective_iff_surjective_and_card balancedAffineF).mpr ⟨hsurj, rfl⟩
      rw [walshTransform_def]
      simp only [map_zero, LinearMap.zero_apply, sub_zero]
      have hbij := Fintype.sum_bijective balancedAffineF hbi
        (fun x ↦ ZMod.stdAddChar (vecDotPairing 2 2 b (balancedAffineF x)))
        (fun y ↦ ZMod.stdAddChar (vecDotPairing 2 2 b y)) (fun _ ↦ rfl)
      rw [hbij, sum_stdAddChar_vecDotPairing]
      simp [(Finset.mem_erase.mp hb).1]
    have hsum0 : ∑ b ∈ Finset.univ.erase (0 : VecSpace 2 2),
        ‖walshTransform (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
          balancedAffineF b 0‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [h0 b hb, norm_zero, zero_pow two_ne_zero]
    rw [hsum0, zero_div]
  have hplat : IsTPlateaued (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2) 2 balancedAffineF := by
    intro b hb a
    let c : VecSpace 2 2 := ![b 0 + b 1, b 0]
    have hlin : ∀ x : VecSpace 2 2,
        vecDotPairing 2 2 b (balancedAffineF x) = vecDotPairing 2 2 c x := fun x ↦ by
      simp only [vecDotPairing_apply]
      revert b c x; decide
    have hsum : walshTransform (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
        balancedAffineF b a =
        ∑ x : VecSpace 2 2, ZMod.stdAddChar (vecDotPairing 2 2 (c - a) x) := by
      rw [walshTransform_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hlin x]; congr 2; rw [map_sub, LinearMap.sub_apply]
    rw [← walshTransform_eq_scalarWalshTransform, hsum, sum_stdAddChar_vecDotPairing]
    split_ifs
    · right; rw [card_vecSpace_two_two]; norm_num
    · left; norm_num
  exact ⟨haff, hsurj, hbal, himb, hplat⟩

/-- Positive witness: `bentVec21F` is vectorial bent, `0`-plateaued, and planar. -/
theorem vecSpace_two_two_bent_witness :
    IsBentVectorial (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 1) bentVec21F ∧
      IsTPlateaued (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 1) 0 bentVec21F ∧
      IsPlanar bentVec21F := by
  have hbent : IsBentVectorial (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 1) bentVec21F := by
    intro b hb a
    have hb1 : b = ![1] := by revert b hb; decide
    subst hb1
    rw [scalarWalshTransform_def]
    have huniv : (Finset.univ : Finset (VecSpace 2 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
      decide
    have hsum_val : ∀ a0 a1 : ZMod 2,
        ‖∑ x ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (VecSpace 2 2)),
          ZMod.stdAddChar (N := 2)
            (vecDotPairing 2 1 ![1] (bentVec21F x) - vecDotPairing 2 2 ![a0, a1] x)‖ ^ 2 = 4 := by
      intro a0 a1
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp_rw [stdAddChar_two_eq_ite]
      have ha0 : a0 = 0 ∨ a0 = 1 := by revert a0; decide
      have ha1 : a1 = 0 ∨ a1 = 1 := by revert a1; decide
      rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;>
        simp [bentVec21F, vecDotPairing_apply, dotProduct, Fin.sum_univ_two] <;> norm_num
    have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    rw [ha_eq, huniv, card_vecSpace_two_two]
    simpa using hsum_val (a 0) (a 1)
  have hplat : IsTPlateaued (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 1) 0 bentVec21F :=
    fun b hb ↦ (isBentScalar_iff_isTPlateauedScalar_zero _
      (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h) _).mp (hbent b hb)
  have hplanar : IsPlanar bentVec21F := by
    rw [isPlanar_iff]
    refine ⟨by decide, fun a ha b ↦ ?_⟩
    rw [show Fintype.card (VecSpace 2 2) / Fintype.card (VecSpace 2 1) = 2 from by decide,
      diffCount_def]
    revert a ha b; decide
  exact ⟨hbent, hplat, hplanar⟩

end Witnesses

end Papers.arxiv_2410_00611
