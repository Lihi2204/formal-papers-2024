module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16379.GreenLiftingCor
public import Papers.arxiv_2411_16379.Pascal
public import Papers.arxiv_2411_16379.PolynomialSteinberg

import Mathlib.FieldTheory.Finite.Basic

/-!
# Lift Reduction, $p$-Multiple Matrix Lifting, and Frobenius Mode-0 Projection

Mod-$p^2$ lift reduction (`liftsModPow_two_of_liftsModPow`), $\mathbb{Q}_p$-to-$\mathbb{Z}_p$
lattice restriction (`liftsToPadicInt_of_liftsToPadic`), the canonical isomorphism `pMulLift`
between $M_r(\mathbb{F}_p)$ and $p M_r(\mathbb{Z}/p^2\mathbb{Z})$, the Frobenius mode-$0$
linear projection $\pi_0 : M_r(\mathbb{F}_p) \to_{\mathbb{F}_p} \mathbb{F}_{p^r}$, and basic
$\mathrm{SL}_2(p^r)$ unipotent-torus conjugation identities.

## Main declarations

- `Papers.arxiv_2411_16379.liftsToPadicInt_of_liftsToPadic`,
  `Papers.arxiv_2411_16379.liftsModPow_two_of_liftsModPow`: lifting monotonicity helpers.
- `Papers.arxiv_2411_16379.pMulLift`, `Papers.arxiv_2411_16379.exists_pMulLift_eq`,
  `Papers.arxiv_2411_16379.pMulLift_inj`, `Papers.arxiv_2411_16379.mul_pMulLift_left`,
  `Papers.arxiv_2411_16379.pMulLift_mul_right`: isomorphism between $M_r(\mathbb{F}_p)$ and
  $p M_r(\mathbb{Z}/p^2\mathbb{Z})$.
- `Papers.arxiv_2411_16379.pi0`, `Papers.arxiv_2411_16379.pi0_one`,
  `Papers.arxiv_2411_16379.pi0_fieldMulMatrixHom_mul`,
  `Papers.arxiv_2411_16379.pi0_fieldMulMatrixGL_zpow_mul`: Frobenius mode-$0$ projection.
- `Papers.arxiv_2411_16379.sl2L_mul`,
  `Papers.arxiv_2411_16379.gammaSL_inv_pow_mul_alphaSL_mul_gammaSL_pow`: Borel generator
  identities in $\mathrm{SL}_2(p^r)$.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 2 (line 280) and Section 4
  (lines 331--365).
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix

section LiftingMonotonicity

/-- Any $\mathbb{Q}_p G$-lift restricts to a $\mathbb{Z}_p G$-lift. -/
theorem liftsToPadicInt_of_liftsToPadic {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    (h : LiftsToPadic p ρ) : LiftsToPadicInt p ρ := by
  rw [liftsToPadic_def] at h
  obtain ⟨U, _, _, _, ρU, _, _, W, le_comap, hFree, hFin, _, hIso⟩ := h
  rw [quotientPrimeRepOfSubmodule_def] at hIso
  rw [liftsToPadicInt_def]
  exact ⟨W, inferInstance, inferInstance, hFree, hFin,
    (ρU.restrictScalars ℤ_[p]).subrepresentation W le_comap, hIso⟩

private noncomputable def repOfMatGL (R : Type*) [CommRing R] {G : Type*} [Group G] {d : ℕ}
    (θ : G →* Matrix.GeneralLinearGroup (Fin d) R) : Representation R G (Fin d → R) where
  toFun g := Matrix.toLin' (θ g : Matrix (Fin d) (Fin d) R)
  map_one' := by simp [Matrix.toLin'_one]; rfl
  map_mul' g h := by simp [Matrix.toLin'_mul]; rfl

lemma castHom_zmodPow_eq_zero_iff {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (r : ZMod (p ^ s)) :
    ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p) r = 0 ↔
      ∃ x : ZMod (p ^ s), (p : ZMod (p ^ s)) * x = r := by
  constructor
  · intro hr
    have hval : ((r.val : ℕ) : ZMod p) = 0 := by simpa [ZMod.castHom_apply] using hr
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff r.val p).mp hval
    refine ⟨(k : ZMod (p ^ s)), ?_⟩
    rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  · rintro ⟨x, rfl⟩; simp [map_mul, map_natCast]

private lemma quotientModPZModEquiv {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) {G : Type*} [Group G]
    {d : ℕ} (θ : G →* Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ s))) :
    IsoRep (quotientPrimeRep p (repOfMatGL (ZMod (p ^ s)) θ))
      (repOfMatGL (ZMod p) ((glReduceModPow p s d hs).comp θ)) := by
  let π := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p)
  let fwd : QuotientModP p (ZMod (p ^ s)) (Fin d → ZMod (p ^ s)) →ₗ[ZMod p] (Fin d → ZMod p) :=
    QuotientModP.liftAddHom p
      { toFun := fun v i ↦ π (v i), map_zero' := by ext i; simp
        map_add' := fun _ _ ↦ by ext i; simp }
  let bwd : (Fin d → ZMod p) →ₗ[ZMod p] QuotientModP p (ZMod (p ^ s)) (Fin d → ZMod (p ^ s)) :=
    { toFun := fun w ↦ QuotientModP.mk p (fun i ↦ (w i).val)
      map_add' := fun u v ↦ by
        rw [← QuotientModP.mk_add, QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
        have hex : ∀ i, ∃ q : ZMod (p ^ s), (p : ZMod (p ^ s)) * q =
            ((u i + v i).val : ZMod (p ^ s)) -
              (((u i).val : ZMod (p ^ s)) + ((v i).val : ZMod (p ^ s))) := fun i ↦
          (castHom_zmodPow_eq_zero_iff hs _).mp (by
            rw [map_sub, map_add, map_natCast, map_natCast, map_natCast,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self])
        choose q hq using hex
        exact ⟨q, funext fun i ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hq i⟩
      map_smul' := fun a w ↦ by
        simp only [RingHom.id_apply, QuotientModP.mk_smul]
        rw [QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
        have hex : ∀ i, ∃ q : ZMod (p ^ s), (p : ZMod (p ^ s)) * q =
            (((a * w i).val : ZMod (p ^ s)) - (a.val : ZMod (p ^ s)) * ((w i).val : _)) :=
          fun i ↦ (castHom_zmodPow_eq_zero_iff hs _).mp (by
            rw [map_sub, map_mul, map_natCast, map_natCast, map_natCast,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self])
        choose q hq using hex
        exact ⟨q, funext fun i ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hq i⟩ }
  have hlinv : ∀ x, bwd (fwd x) = x := fun x ↦ by
    rcases QuotientModP.mk_surjective p x with ⟨v, rfl⟩
    simp only [fwd, bwd, QuotientModP.liftAddHom_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
    have hex : ∀ i, ∃ q : ZMod (p ^ s), (p : ZMod (p ^ s)) * q = ((π (v i)).val : _) - v i :=
      fun i ↦ (castHom_zmodPow_eq_zero_iff hs _).mp (by
        rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self])
    choose q hq using hex
    exact ⟨q, funext fun i ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hq i⟩
  have hrinv : ∀ y, fwd (bwd y) = y := fun y ↦ by
    ext i
    simp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk, QuotientModP.liftAddHom_mk,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [isoRep_iff]
  refine ⟨LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hrinv) (LinearMap.ext hlinv), fun g x ↦ ?_⟩
  rcases QuotientModP.mk_surjective p x with ⟨v, rfl⟩
  ext i
  rw [LinearEquiv.coe_ofLinearMap]
  change fwd (quotientPrimeRep p (repOfMatGL (ZMod (p ^ s)) θ) g (QuotientModP.mk p v)) i =
    (repOfMatGL (ZMod p) ((glReduceModPow p s d hs).comp θ) g (fwd (QuotientModP.mk p v))) i
  rw [quotientPrimeRep_apply_mk]
  simp only [fwd, QuotientModP.liftAddHom_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  change π ((repOfMatGL (ZMod (p ^ s)) θ g v) i) =
    (repOfMatGL (ZMod p) ((glReduceModPow p s d hs).comp θ) g (fun j ↦ π (v j))) i
  simp only [repOfMatGL, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, MonoidHom.coe_comp, Function.comp_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, glReduceModPow_apply_entry]

/-- If an $\mathbb{F}_p G$-module $V$ lifts to $\mathbb{Z}/p^s\mathbb{Z}$ with $s \ge 2$, then
it lifts to $\mathbb{Z}/p^2\mathbb{Z}$ (`LiftingRepresentations.tex`, line 280). -/
theorem liftsModPow_two_of_liftsModPow {p s : ℕ} [Fact p.Prime] (hs : 2 ≤ s) {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    (h : LiftsModPow p s ρ) : LiftsModPow p 2 ρ := by
  classical
  rw [liftsModPow_def] at h ⊢
  obtain ⟨W, _, _, hFree, hFin, ρW, hIso⟩ := h
  have : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  let d := Fintype.card (Module.Free.ChooseBasisIndex (ZMod (p ^ s)) W)
  let eqIdx := Fintype.equivFin (Module.Free.ChooseBasisIndex (ZMod (p ^ s)) W)
  let bW : Module.Basis (Fin d) (ZMod (p ^ s)) W :=
    (Module.Free.chooseBasis (ZMod (p ^ s)) W).reindex eqIdx
  let eW := bW.equivFun
  let ρW₁ : Representation (ZMod (p ^ s)) G (Fin d → ZMod (p ^ s)) :=
    { toFun := fun g ↦ eW.toLinearMap ∘ₗ ρW g ∘ₗ eW.symm.toLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ ↦ by ext v i; simp [map_mul] }
  let eAll : ρW.Equiv ρW₁ := Representation.Equiv.mk eW fun g ↦ by ext w; simp [ρW₁]
  have hidMat : LinearMap.toMatrix' (LinearMap.id :
      (Fin d → ZMod (p ^ s)) →ₗ[ZMod (p ^ s)] (Fin d → ZMod (p ^ s))) = 1 :=
    LinearMap.toMatrix'_id
  let θs : G →* Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ s)) :=
    { toFun := fun g ↦
        { val := LinearMap.toMatrix' (ρW₁ g)
          inv := LinearMap.toMatrix' (ρW₁ g⁻¹)
          val_inv := by
            rw [← LinearMap.toMatrix'_mul, ← map_mul, mul_inv_cancel, map_one]
            exact hidMat
          inv_val := by
            rw [← LinearMap.toMatrix'_mul, ← map_mul, inv_mul_cancel, map_one]
            exact hidMat }
      map_one' := Units.ext (by
        change LinearMap.toMatrix' (ρW₁ 1) = 1; rw [map_one]; exact hidMat)
      map_mul' := fun g₁ g₂ ↦ Units.ext (by
        change LinearMap.toMatrix' (ρW₁ (g₁ * g₂)) = LinearMap.toMatrix' (ρW₁ g₁) * _
        rw [map_mul, LinearMap.toMatrix'_mul]) }
  let πs2 := ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ 2))
  let θ2 := (Matrix.GeneralLinearGroup.map πs2).comp θs
  have hred : (glReduceModPow p 2 d (by decide)).comp θ2 =
      (glReduceModPow p s d (by omega)).comp θs := by
    ext g i j
    simp only [MonoidHom.coe_comp, Function.comp_apply, glReduceModPow_apply_entry,
      Matrix.GeneralLinearGroup.map_apply, θ2, πs2]
    have hv := (ZMod.natCast_zmod_val ((θs g : Matrix (Fin d) (Fin d) (ZMod (p ^ s))) i j)).symm
    conv_lhs => rw [hv, map_natCast, map_natCast]
    conv_rhs => rw [hv, map_natCast]
  have hqW : IsoRep (quotientPrimeRep p ρW) (quotientPrimeRep p ρW₁) := by
    rw [isoRep_iff]
    let f : QuotientModP p (ZMod (p ^ s)) W →ₗ[ZMod p]
        QuotientModP p (ZMod (p ^ s)) (Fin d → ZMod (p ^ s)) :=
      QuotientModP.liftAddHom p
        { toFun := fun w ↦ QuotientModP.mk p (eW w), map_zero' := by simp
          map_add' := fun _ _ ↦ by simp }
    let g : QuotientModP p (ZMod (p ^ s)) (Fin d → ZMod (p ^ s)) →ₗ[ZMod p]
        QuotientModP p (ZMod (p ^ s)) W :=
      QuotientModP.liftAddHom p
        { toFun := fun w ↦ QuotientModP.mk p (eW.symm w), map_zero' := by simp
          map_add' := fun _ _ ↦ by simp }
    refine ⟨LinearEquiv.ofLinearMap f g
      (LinearMap.ext fun x ↦ by rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩; simp [f, g])
      (LinearMap.ext fun x ↦ by rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩; simp [f, g]),
      fun grp x ↦ ?_⟩
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    simp only [LinearEquiv.coe_ofLinearMap, quotientPrimeRep_apply_mk, f,
      QuotientModP.liftAddHom_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact congrArg (QuotientModP.mk p) (LinearMap.congr_fun (eAll.isIntertwining' grp) w)
  have hrep : ρW₁ = repOfMatGL (ZMod (p ^ s)) θs :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
      change (ρW₁ g v) i = (Matrix.toLin' (LinearMap.toMatrix' (ρW₁ g)) v) i
      rw [Matrix.toLin'_toMatrix']
  have hq2 := quotientModPZModEquiv (p := p) (s := 2) (by decide) θ2
  have hqs := quotientModPZModEquiv (p := p) (s := s) (by omega) θs
  rw [hred] at hq2
  rw [← hrep] at hqs
  refine ⟨Fin d → ZMod (p ^ 2), inferInstance, inferInstance, inferInstance, inferInstance,
    repOfMatGL (ZMod (p ^ 2)) θ2, hq2.trans (hqs.symm.trans (hqW.symm.trans hIso))⟩

end LiftingMonotonicity

section PMulLiftAndPi0

private lemma p_mul_p_eq_zero (p : ℕ) : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]

/-- Lift a mod-$p$ matrix $M \in M_m(\mathbb{F}_p)$ to $p \cdot \tilde{M} \in
p M_m(\mathbb{Z}/p^2\mathbb{Z})$. -/
def pMulLift (p : ℕ) {m : Type*} (M : Matrix m m (ZMod p)) :
    Matrix m m (ZMod (p ^ 2)) :=
  Matrix.of fun i j ↦ (p : ZMod (p ^ 2)) * (M i j).val

@[simp]
theorem pMulLift_apply (p : ℕ) {m : Type*} (M : Matrix m m (ZMod p)) (i j : m) :
    pMulLift p M i j = (p : ZMod (p ^ 2)) * (M i j).val := by
  rw [pMulLift, Matrix.of_apply]

theorem pMulLift_zero (p : ℕ) {m : Type*} :
    pMulLift p (0 : Matrix m m (ZMod p)) = 0 := by
  ext i j; simp

theorem pMulLift_add (p : ℕ) [Fact p.Prime] {m : Type*}
    (A B : Matrix m m (ZMod p)) :
    pMulLift p (A + B) = pMulLift p A + pMulLift p B := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  ext i j
  change (p : ZMod (p ^ 2)) * ((A i j + B i j).val : ZMod (p ^ 2)) =
    (p : ZMod (p ^ 2)) * (A i j).val + (p : ZMod (p ^ 2)) * (B i j).val
  have hk : ((A i j + B i j).val : ZMod (p ^ 2)) +
      (p : ZMod (p ^ 2)) * (((A i j).val + (B i j).val) / p : ℕ) =
      ((A i j).val : ZMod (p ^ 2)) + (B i j).val := by
    rw [ZMod.val_add, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, Nat.cast_add]
  rw [← mul_add, ← hk, mul_add, ← mul_assoc, p_mul_p_eq_zero, zero_mul, add_zero]

theorem pMulLift_sum (p : ℕ) [Fact p.Prime] {m ι : Type*} (s : Finset ι)
    (f : ι → Matrix m m (ZMod p)) :
    pMulLift p (∑ k ∈ s, f k) = ∑ k ∈ s, pMulLift p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pMulLift_zero p
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pMulLift_add, ih]

theorem pMulLift_neg (p : ℕ) [Fact p.Prime] {m : Type*} (A : Matrix m m (ZMod p)) :
    pMulLift p (-A) = -pMulLift p A := by
  rw [eq_neg_iff_add_eq_zero, ← pMulLift_add, neg_add_cancel, pMulLift_zero]

theorem pMulLift_sub (p : ℕ) [Fact p.Prime] {m : Type*} (A B : Matrix m m (ZMod p)) :
    pMulLift p (A - B) = pMulLift p A - pMulLift p B := by
  rw [sub_eq_add_neg, pMulLift_add, pMulLift_neg, ← sub_eq_add_neg]

theorem pMulLift_smul (p : ℕ) [Fact p.Prime] {m : Type*} (c : ZMod p)
    (A : Matrix m m (ZMod p)) :
    pMulLift p (c • A) = (c.val : ZMod (p ^ 2)) • pMulLift p A := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  ext i j
  change (p : ZMod (p ^ 2)) * ((c * A i j).val : ZMod (p ^ 2)) =
    (c.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (A i j).val)
  have hk : ((c * A i j).val : ZMod (p ^ 2)) +
      (p : ZMod (p ^ 2)) * ((c.val * (A i j).val / p : ℕ) : ZMod (p ^ 2)) =
      (c.val : ZMod (p ^ 2)) * (A i j).val := by
    rw [ZMod.val_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, Nat.cast_mul]
  calc (p : ZMod (p ^ 2)) * ((c * A i j).val : ZMod (p ^ 2))
      = (p : ZMod (p ^ 2)) * ((c * A i j).val : ZMod (p ^ 2)) +
          ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            ((c.val * (A i j).val / p : ℕ) : ZMod (p ^ 2)) := by
          rw [p_mul_p_eq_zero, zero_mul, add_zero]
    _ = (p : ZMod (p ^ 2)) * (((c * A i j).val : ZMod (p ^ 2)) +
          (p : ZMod (p ^ 2)) * ((c.val * (A i j).val / p : ℕ) : ZMod (p ^ 2))) := by ring
    _ = (c.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (A i j).val) := by rw [hk]; ring

theorem pMulLift_inj (p : ℕ) [Fact p.Prime] {m : Type*} :
    Function.Injective (pMulLift p (m := m)) := by
  intro A B h; ext i j
  have hij : (p : ZMod (p ^ 2)) * (A i j).val = (p : ZMod (p ^ 2)) * (B i j).val :=
    congrFun (congrFun h i) j
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0.ne'⟩
  have hsub : (p : ZMod (p ^ 2)) * ((A i j).val - (B i j).val) = 0 := by rw [mul_sub, hij, sub_self]
  have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * ((A i j).val - (B i j).val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hsub
  have hdvd2 : (p : ℤ) ∣ ((A i j).val : ℤ) - (B i j).val := by
    rw [Nat.cast_pow, pow_two, mul_dvd_mul_iff_left (Int.natCast_pos.mpr hp0).ne'] at hdvd
    exact hdvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hdvd2
  exact hdvd2

theorem exists_pMulLift_eq (p : ℕ) [Fact p.Prime] {m : Type*}
    {q : Matrix m m (ZMod (p ^ 2))} (hq : IsPMultipleMatrix p q) :
    ∃ Q : Matrix m m (ZMod p), q = pMulLift p Q := by
  rw [isPMultipleMatrix_def] at hq
  choose c hc using hq
  refine ⟨Matrix.of fun i j ↦ ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (c i j),
    ?_⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  ext i j; simp only [pMulLift_apply, Matrix.of_apply, hc i j]
  have hker : ((ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (c i j)).val :
      ZMod (p ^ 2)) - c i j = (p : ZMod (p ^ 2)) *
      (((c i j).val / p : ℕ) : ZMod (p ^ 2)) * (-1) := by
    have hval : ((ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (c i j)).val : ℕ) =
        (c i j).val % p := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hcast : (((c i j).val % p : ℕ) : ZMod (p ^ 2)) +
        (p : ZMod (p ^ 2)) * (((c i j).val / p : ℕ) : ZMod (p ^ 2)) = c i j := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    rw [hval]; nth_rw 2 [← hcast]; ring
  have hm := congrArg ((p : ZMod (p ^ 2)) * ·) hker
  rw [mul_sub, mul_assoc, ← mul_assoc (p : ZMod (p ^ 2)) p, p_mul_p_eq_zero,
    zero_mul, sub_eq_zero] at hm
  exact hm.symm

theorem pMulLift_isPMultipleMatrix (p : ℕ) {m : Type*} (M : Matrix m m (ZMod p)) :
    IsPMultipleMatrix p (pMulLift p M) := by
  rw [isPMultipleMatrix_def]
  exact fun i j ↦ ⟨(M i j).val, pMulLift_apply p M i j⟩

theorem mul_pMulLift_left {p : ℕ} [Fact p.Prime] {m : Type*} [Fintype m]
    (A : Matrix m m (ZMod (p ^ 2))) (Q : Matrix m m (ZMod p)) :
    A * pMulLift p Q =
      pMulLift p (A.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) * Q) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hEntry : ∀ i k, (p : ZMod (p ^ 2)) * A i k = (p : ZMod (p ^ 2)) * ((π (A i k)).val) := by
    intro i k
    have hval : ((π (A i k)).val : ℕ) = (A i k).val % p := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hcast : (((A i k).val % p : ℕ) : ZMod (p ^ 2)) +
        (p : ZMod (p ^ 2)) * (((A i k).val / p : ℕ) : ZMod (p ^ 2)) = A i k := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    calc (p : ZMod (p ^ 2)) * A i k
        = (p : ZMod (p ^ 2)) * ((((A i k).val % p : ℕ) : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (((A i k).val / p : ℕ) : ZMod (p ^ 2))) := by rw [hcast]
      _ = (p : ZMod (p ^ 2)) * ((π (A i k)).val) := by
          rw [mul_add, ← mul_assoc, p_mul_p_eq_zero, zero_mul, add_zero, hval]
  ext i j
  change ∑ k : m, A i k * ((p : ZMod (p ^ 2)) * (Q k j).val) =
    (p : ZMod (p ^ 2)) * ((∑ k : m, π (A i k) * Q k j).val : ZMod (p ^ 2))
  trans ∑ k : m, (p : ZMod (p ^ 2)) * (((π (A i k)).val : ZMod (p ^ 2)) * ((Q k j).val))
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, mul_comm (A i k) (p : ZMod (p ^ 2)), hEntry, mul_assoc]
  · rw [← Finset.mul_sum]
    have hdv : (p : ℤ) ∣ (((∑ k : m, π (A i k) * Q k j).val : ℤ) -
        ∑ k : m, ((π (A i k)).val : ℤ) * (Q k j).val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [Int.cast_sum]
    obtain ⟨d, hd⟩ := hdv
    have hZ : (((∑ k : m, π (A i k) * Q k j).val : ZMod (p ^ 2)) -
        ∑ k : m, ((π (A i k)).val : ZMod (p ^ 2)) * (Q k j).val) =
        (p : ZMod (p ^ 2)) * d := by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hd; push_cast at this; exact this
    have hm := congrArg ((p : ZMod (p ^ 2)) * ·) hZ
    rw [mul_sub, ← mul_assoc, p_mul_p_eq_zero, zero_mul, sub_eq_zero] at hm
    exact hm.symm

theorem pMulLift_mul_right {p : ℕ} [Fact p.Prime] {m : Type*} [Fintype m]
    (Q : Matrix m m (ZMod p)) (B : Matrix m m (ZMod (p ^ 2))) :
    pMulLift p Q * B =
      pMulLift p (Q * B.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hEntry : ∀ k j, (p : ZMod (p ^ 2)) * B k j = (p : ZMod (p ^ 2)) * ((π (B k j)).val) := by
    intro k j
    have hval : ((π (B k j)).val : ℕ) = (B k j).val % p := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hcast : (((B k j).val % p : ℕ) : ZMod (p ^ 2)) +
        (p : ZMod (p ^ 2)) * (((B k j).val / p : ℕ) : ZMod (p ^ 2)) = B k j := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    calc (p : ZMod (p ^ 2)) * B k j
        = (p : ZMod (p ^ 2)) * ((((B k j).val % p : ℕ) : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (((B k j).val / p : ℕ) : ZMod (p ^ 2))) := by rw [hcast]
      _ = (p : ZMod (p ^ 2)) * ((π (B k j)).val) := by
          rw [mul_add, ← mul_assoc, p_mul_p_eq_zero, zero_mul, add_zero, hval]
  ext i j
  change ∑ k : m, ((p : ZMod (p ^ 2)) * (Q i k).val) * B k j =
    (p : ZMod (p ^ 2)) * ((∑ k : m, Q i k * π (B k j)).val : ZMod (p ^ 2))
  trans ∑ k : m, (p : ZMod (p ^ 2)) * (((Q i k).val : ZMod (p ^ 2)) * ((π (B k j)).val))
  · refine Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_assoc (p : ZMod (p ^ 2)), mul_comm ((Q i k).val : ZMod (p ^ 2)) (B k j),
        ← mul_assoc (p : ZMod (p ^ 2)) (B k j), hEntry, mul_assoc,
        mul_comm ((π (B k j)).val : ZMod (p ^ 2)) ((Q i k).val : ZMod (p ^ 2))]
  · rw [← Finset.mul_sum]
    have hdv : (p : ℤ) ∣ (((∑ k : m, Q i k * π (B k j)).val : ℤ) -
        ∑ k : m, ((Q i k).val : ℤ) * (π (B k j)).val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [Int.cast_sum]
    obtain ⟨d, hd⟩ := hdv
    have hZ : (((∑ k : m, Q i k * π (B k j)).val : ZMod (p ^ 2)) -
        ∑ k : m, ((Q i k).val : ZMod (p ^ 2)) * (π (B k j)).val) = (p : ZMod (p ^ 2)) * d := by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hd; push_cast at this; exact this
    have hm := congrArg ((p : ZMod (p ^ 2)) * ·) hZ
    rw [mul_sub, ← mul_assoc, p_mul_p_eq_zero, zero_mul, sub_eq_zero] at hm
    exact hm.symm

theorem p_smul_eq_pMulLift {p : ℕ} [Fact p.Prime] {m : Type*}
    (A : Matrix m m (ZMod (p ^ 2))) :
    (p : ZMod (p ^ 2)) • A =
      pMulLift p (A.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  ext i j
  change (p : ZMod (p ^ 2)) * A i j = (p : ZMod (p ^ 2)) * (π (A i j)).val
  have hval : ((π (A i j)).val : ℕ) = (A i j).val % p := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hcast : (((A i j).val % p : ℕ) : ZMod (p ^ 2)) +
      (p : ZMod (p ^ 2)) * (((A i j).val / p : ℕ) : ZMod (p ^ 2)) = A i j := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
  calc (p : ZMod (p ^ 2)) * A i j
      = (p : ZMod (p ^ 2)) * ((((A i j).val % p : ℕ) : ZMod (p ^ 2)) +
          (p : ZMod (p ^ 2)) * (((A i j).val / p : ℕ) : ZMod (p ^ 2))) := by rw [hcast]
    _ = (p : ZMod (p ^ 2)) * ((π (A i j)).val) := by
        rw [mul_add, ← mul_assoc, p_mul_p_eq_zero, zero_mul, add_zero, hval]

theorem pMulLift_blockEntry (p n r : ℕ)
    (Q : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod p)) (i j : Fin (n + 1)) :
    blockEntry n r (pMulLift p Q) i j = pMulLift p (blockEntry n r Q i j) := by
  ext a b; rw [blockEntry_apply, pMulLift_apply, pMulLift_apply, blockEntry_apply]

private noncomputable def basisActionMap (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) (ZMod p)) (x : GaloisField p r) : GaloisField p r :=
  ∑ i : Fin r, ∑ j : Fin r,
    ((galoisFieldBasis p r hr).repr x i * M i j) • galoisFieldBasis p r hr j

private lemma basisActionMap_zero_arg (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) (ZMod p)) : basisActionMap p r hr M 0 = 0 := by
  rw [basisActionMap]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_zero, Finsupp.zero_apply, zero_mul, zero_smul]

private lemma basisActionMap_add (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (M₁ M₂ : Matrix (Fin r) (Fin r) (ZMod p)) (x : GaloisField p r) :
    basisActionMap p r hr (M₁ + M₂) x =
      basisActionMap p r hr M₁ x + basisActionMap p r hr M₂ x := by
  simp only [basisActionMap, Matrix.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

private lemma basisActionMap_smul (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (c : ZMod p)
    (M : Matrix (Fin r) (Fin r) (ZMod p)) (x : GaloisField p r) :
    basisActionMap p r hr (c • M) x = c • basisActionMap p r hr M x := by
  simp only [basisActionMap, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_left_comm]

private lemma basisActionMap_one (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (x : GaloisField p r) :
    basisActionMap p r hr 1 x = x := by
  simp only [basisActionMap, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact (galoisFieldBasis p r hr).sum_repr x

private lemma basisActionMap_mul (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (M₁ M₂ : Matrix (Fin r) (Fin r) (ZMod p)) (x : GaloisField p r) :
    basisActionMap p r hr (M₁ * M₂) x =
      basisActionMap p r hr M₂ (basisActionMap p r hr M₁ x) := by
  dsimp only [basisActionMap]
  have hrep : ∀ a : Fin r, (galoisFieldBasis p r hr).repr
      (∑ i : Fin r, ∑ j : Fin r,
        ((galoisFieldBasis p r hr).repr x i * M₁ i j) • galoisFieldBasis p r hr j) a =
      ∑ i : Fin r, (galoisFieldBasis p r hr).repr x i * M₁ i a := fun a ↦ by
    change (Finsupp.applyAddHom a) ((galoisFieldBasis p r hr).repr _) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    simp only [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp_rw [hrep, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc]

private lemma basisActionMap_fieldMulMatrixHom (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (a x : GaloisField p r) :
    basisActionMap p r hr (fieldMulMatrixHom p r hr a) x = a * x := by
  have hx : x = ∑ i : Fin r, (galoisFieldBasis p r hr).repr x i • galoisFieldBasis p r hr i :=
    ((galoisFieldBasis p r hr).sum_repr x).symm
  conv_rhs => rw [hx, Finset.mul_sum]
  simp only [basisActionMap, fieldMulMatrixHom_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.mul_smul_comm]
  have hbi : a * galoisFieldBasis p r hr i = ∑ j : Fin r,
      (galoisFieldBasis p r hr).repr (a * galoisFieldBasis p r hr i) j •
        galoisFieldBasis p r hr j := ((galoisFieldBasis p r hr).sum_repr _).symm
  conv_rhs => rw [hbi, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]

/-- The Frobenius mode-$0$ projection $\pi_0 : M_r(\mathbb{F}_p) \to_{\mathbb{F}_p}
\mathbb{F}_{p^r}$ given by $\pi_0(M) = -\sum_{u \in \mathbb{F}_{p^r}^\times}
u^{-1} \phi(M)(u)$, which collapses left and right multiplication by
$\mathrm{fieldMulMatrixHom}(a)$ into scalar multiplication by $a \in \mathbb{F}_{p^r}$. -/
noncomputable def pi0 (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Matrix (Fin r) (Fin r) (ZMod p) →ₗ[ZMod p] GaloisField p r :=
  let _ : Fintype (GaloisField p r)ˣ := Fintype.ofFinite _
  { toFun := fun M ↦ -∑ u : (GaloisField p r)ˣ, u⁻¹.1 * basisActionMap p r hr M u.1
    map_add' := fun M₁ M₂ ↦ by
      simp only [basisActionMap_add, mul_add, Finset.sum_add_distrib, neg_add]
    map_smul' := fun c M ↦ by
      simp only [RingHom.id_apply, basisActionMap_smul, Algebra.mul_smul_comm, ← Finset.smul_sum,
        smul_neg] }

theorem pi0_one (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) : pi0 p r hr 1 = 1 := by
  classical
  dsimp only [pi0, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [basisActionMap_one, Units.inv_mul, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_units, GaloisField.card p r (Nat.ne_zero_of_lt hr),
    nsmul_one]
  have hcard : p ^ r - 1 + 1 = p ^ r :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have hzero : ((p ^ r : ℕ) : GaloisField p r) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (Nat.ne_zero_of_lt hr)]
  rw [← hcard, Nat.cast_add, Nat.cast_one] at hzero
  rw [eq_neg_of_add_eq_zero_left hzero, neg_neg]

theorem pi0_natCast (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (k : ℕ) :
    pi0 p r hr (k : Matrix (Fin r) (Fin r) (ZMod p)) = (k : GaloisField p r) := by
  rw [← nsmul_one, ← nsmul_one, map_nsmul, pi0_one]

theorem pi0_fieldMulMatrixHom_mul (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (a b : GaloisField p r)
    (M : Matrix (Fin r) (Fin r) (ZMod p)) :
    pi0 p r hr (fieldMulMatrixHom p r hr a * M * fieldMulMatrixHom p r hr b) =
      a * b * pi0 p r hr M := by
  classical
  dsimp only [pi0, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [basisActionMap_mul, basisActionMap_fieldMulMatrixHom]
  by_cases ha : a = 0
  · subst ha
    have hz := basisActionMap_zero_arg p r hr M
    simp only [zero_mul, hz, mul_zero, Finset.sum_const_zero, neg_zero]
  · let ua : (GaloisField p r)ˣ := Units.mk0 a ha
    rw [mul_neg, Finset.mul_sum]; congr 1
    refine Finset.sum_equiv (Equiv.mulLeft ua) (fun _ ↦ by simp) fun u _ ↦ ?_
    have hua : ((Equiv.mulLeft ua u)⁻¹).1 = u⁻¹.1 * a⁻¹ := by
      change (ua * u)⁻¹.1 = u⁻¹.1 * a⁻¹; rw [_root_.mul_inv_rev, Units.val_mul]; rfl
    have hmul : (Equiv.mulLeft ua u).1 = a * u.1 := rfl
    rw [hmul, hua]
    calc u⁻¹.1 * (b * basisActionMap p r hr M (a * u.1))
        = (a * a⁻¹) * (u⁻¹.1 * (b * basisActionMap p r hr M (a * u.1))) := by
          rw [mul_inv_cancel₀ ha, one_mul]
      _ = a * b * (u⁻¹.1 * a⁻¹ * basisActionMap p r hr M (a * u.1)) := by ring

theorem pi0_fieldMulMatrixGL_zpow_mul (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (lam : (GaloisField p r)ˣ) (k₁ k₂ : ℤ) (M : Matrix (Fin r) (Fin r) (ZMod p)) :
    pi0 p r hr
        (((fieldMulMatrixGL p r hr lam ^ k₁ :
            Matrix.GeneralLinearGroup (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)) * M *
          ((fieldMulMatrixGL p r hr lam ^ k₂ :
            Matrix.GeneralLinearGroup (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p))) =
      ((lam ^ (k₁ + k₂) : (GaloisField p r)ˣ) : GaloisField p r) * pi0 p r hr M := by
  have hnat : ∀ (u : (GaloisField p r)ˣ) (n : ℕ), ((fieldMulMatrixGL p r hr u ^ n :
      Matrix.GeneralLinearGroup (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)) =
      fieldMulMatrixHom p r hr ((u ^ n : (GaloisField p r)ˣ) : GaloisField p r) := fun u n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Units.val_mul, ih, fieldMulMatrixGL_coe, ← map_mul, pow_succ,
        Units.val_mul]
  have hinv : (fieldMulMatrixGL p r hr lam)⁻¹ = fieldMulMatrixGL p r hr lam⁻¹ := by
    have hmul : fieldMulMatrixGL p r hr lam * fieldMulMatrixGL p r hr lam⁻¹ = 1 := by
      apply Units.ext; rw [Units.val_mul, fieldMulMatrixGL_coe, fieldMulMatrixGL_coe,
        ← map_mul, Units.mul_inv, map_one, Units.val_one]
    exact _root_.inv_eq_of_mul_eq_one_right hmul
  have hpow : ∀ k : ℤ, ((fieldMulMatrixGL p r hr lam ^ k :
      Matrix.GeneralLinearGroup (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)) =
      fieldMulMatrixHom p r hr ((lam ^ k : (GaloisField p r)ˣ) : GaloisField p r) := fun k ↦ by
    cases k with
    | ofNat n => exact hnat lam n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, hinv, hnat lam⁻¹ (n + 1), zpow_negSucc, ← inv_pow]
  rw [hpow k₁, hpow k₂, pi0_fieldMulMatrixHom_mul, ← Units.val_mul, ← zpow_add]

end PMulLiftAndPi0

section SL2BorelIdentities

/-- Multiplication law for lower-triangular unipotent matrices in $\mathrm{SL}_2(p^r)$. -/
theorem sl2L_mul (p r : ℕ) [Fact p.Prime] (s t : GaloisField p r) :
    sl2L p r s * sl2L p r t = sl2L p r (s + t) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, sl2L_coe, sl2L_coe, sl2L_coe, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem gammaSL_pow (p r : ℕ) [Fact p.Prime] (lam : (GaloisField p r)ˣ) (k : ℕ) :
    gammaSL p r lam ^ k = gammaSL p r (lam ^ k) := by
  apply Subtype.ext
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, gammaSL_coe, gammaSL_coe,
      Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, mul_comm]

/-- Conjugating $\alpha$ by $\gamma^k$ yields $\mathrm{sl2L}((\lambda^2)^k)$ in
$\mathrm{SL}_2(p^r)$. -/
theorem gammaSL_inv_pow_mul_alphaSL_mul_gammaSL_pow (p r : ℕ) [Fact p.Prime]
    (lam : (GaloisField p r)ˣ) (k : ℕ) :
    (gammaSL p r lam)⁻¹ ^ k * alphaSL p r * gammaSL p r lam ^ k =
      sl2L p r ((lam.1 ^ 2) ^ k) := by
  rw [gammaSL_inv, gammaSL_pow, gammaSL_pow]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    gammaSL_coe, alphaSL_coe, gammaSL_coe, sl2L_coe, Matrix.mul_fin_two, Matrix.mul_fin_two]
  have h1 : lam⁻¹.1 * lam.1 = 1 := Units.inv_mul lam
  ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · calc (lam⁻¹.1 ^ k * 1 + 0 * 1) * lam.1 ^ k + (lam⁻¹.1 ^ k * 0 + 0 * 1) * 0
        = (lam⁻¹.1 * lam.1) ^ k := by ring
      _ = 1 := by rw [h1, one_pow]
  · ring
  · rw [inv_inv]; ring
  · rw [inv_inv]
    calc (0 * 1 + lam.1 ^ k * 1) * 0 + (0 * 0 + lam.1 ^ k * 1) * lam⁻¹.1 ^ k
        = (lam⁻¹.1 * lam.1) ^ k := by ring
      _ = 1 := by rw [h1, one_pow]

end SL2BorelIdentities

end Papers.arxiv_2411_16379
