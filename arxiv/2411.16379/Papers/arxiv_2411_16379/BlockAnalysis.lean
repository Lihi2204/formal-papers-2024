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

public import Papers.arxiv_2411_16379.BlockAnalysisBase

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Borel Lift Extraction and Master Block-Matrix Equations

Extraction of normalized mod-$p^2$ matrix representations for the Borel generators
$\alpha, \gamma \in \mathrm{SL}_2(p^r)$ from any $\mathbb{Z}/p^2\mathbb{Z}$-lift of
$V_n(p^r)$ (`BorelLiftData`, `exists_borelLiftData`), together with the universal row-$0$ and
row-$1$ order-$p$ block equations `(4.1.2)` and the Frobenius mode-$0$ commutator equation
`(4.1.3)`.

## Main declarations

- `Papers.arxiv_2411_16379.BorelLiftData`, `Papers.arxiv_2411_16379.exists_borelLiftData`,
  `Papers.arxiv_2411_16379.exists_borelLiftData_pascal`: normalized mod-$p^2$ Borel matrix lift
  extraction (`LiftingRepresentations.tex`, lines 331--344).
- `Papers.arxiv_2411_16379.BorelLiftData.orderP_row0`,
  `Papers.arxiv_2411_16379.BorelLiftData.orderP_row1`: master block equations for rows $0$ and
  $1$ of $(1 + a_0 + q)^p = 1$ (`(4.1.2)`).
- `Papers.arxiv_2411_16379.BorelLiftData.pi0_commutator`: master Frobenius mode-$0$ commutator
  equation $[b, b^c]_{i, j} = 0$ for $i \le j + 1$ (`(4.1.3)`).

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 4 (lines 331--365, equations
  `(4.1.1)`, `(4.1.2)`, `(4.1.3)`).
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix

section BorelLiftExtraction

private lemma isUnit_of_castHom_isUnit {p : ℕ} [Fact p.Prime] (x : ZMod (p ^ 2))
    (hx : IsUnit (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x)) :
    IsUnit x := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨u, hu⟩ := hx
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let y : ZMod (p ^ 2) := (u⁻¹.1.val : ZMod (p ^ 2))
  have hker : π (x * y - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ← hu, show π y = u⁻¹.1 by
      rw [show y = (u⁻¹.1.val : ZMod (p ^ 2)) from rfl, map_natCast, ZMod.natCast_zmod_val],
      Units.mul_inv, sub_self]
  obtain ⟨z, hz⟩ := (castHom_zmodPow_eq_zero_iff (p := p) (s := 2) (by decide) (x * y - 1)).mp hker
  have hsq : (x * y - 1) ^ 2 = 0 := by
    rw [← hz, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hid : x * (y * (2 - x * y)) = 1 := by linear_combination -hsq
  exact isUnit_iff_exists_inv.mpr ⟨y * (2 - x * y), hid⟩

private lemma exists_lift_fieldMulMatrixGL {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (lam : (GaloisField p r)ˣ) :
    ∃ C : Matrix.GeneralLinearGroup (Fin r) (ZMod (p ^ 2)),
      C ^ (p ^ r - 1) = 1 ∧ glReduceModPow p 2 r (by decide) C = fieldMulMatrixGL p r hr lam := by
  classical
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  let Cbar := fieldMulMatrixGL p r hr lam
  let M : Matrix (Fin r) (Fin r) (ZMod (p ^ 2)) :=
    Matrix.of fun i j ↦ ((Cbar.1 i j).val : ZMod (p ^ 2))
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hMred : M.map π = Cbar.1 := by
    ext i j; rw [Matrix.map_apply, show M i j = ((Cbar.1 i j).val : ZMod (p ^ 2)) from rfl,
      map_natCast, ZMod.natCast_zmod_val]
  have hdet : IsUnit M.det := by
    apply isUnit_of_castHom_isUnit (p := p)
    have hπdet : π M.det = (M.map π).det := RingHom.map_det π M
    rw [hπdet, hMred]
    exact isUnit_iff_exists_inv.mpr ⟨Cbar⁻¹.1.det, by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]⟩
  let C₀ : Matrix.GeneralLinearGroup (Fin r) (ZMod (p ^ 2)) := Matrix.nonsingInvUnit M hdet
  have hC₀_red : glReduceModPow p 2 r (by decide) C₀ = Cbar := by
    ext i j
    rw [glReduceModPow_apply_entry]
    change π (M i j) = Cbar.1 i j
    exact congrFun (congrFun hMred i) j
  let m := p ^ r - 1
  have hm_pos : 0 < m := Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  have hCbar_pow_nat : ∀ t : ℕ, ((Cbar ^ t : Matrix.GeneralLinearGroup (Fin r) (ZMod p)) :
      Matrix (Fin r) (Fin r) (ZMod p)) =
      fieldMulMatrixHom p r hr ((lam ^ t : (GaloisField p r)ˣ) : GaloisField p r) := fun t ↦ by
    induction t with
    | zero => rw [pow_zero, pow_zero, Units.val_one, Units.val_one, map_one]
    | succ t ih =>
      rw [pow_succ, Units.val_mul, ih, show (Cbar : Matrix (Fin r) (Fin r) (ZMod p)) =
        fieldMulMatrixHom p r hr lam.1 from fieldMulMatrixGL_coe p r hr lam,
        ← map_mul, pow_succ, Units.val_mul]
  have hCbar_pow : Cbar ^ m = 1 := by
    have : Fintype (GaloisField p r) := Fintype.ofFinite _
    have hlam : lam ^ m = 1 := by
      have hc : Fintype.card (GaloisField p r)ˣ = m := by
        rw [Fintype.card_units, Fintype.card_eq_nat_card, GaloisField.card p r (by omega)]
      rw [← hc]; exact pow_card_eq_one
    apply Units.ext
    rw [hCbar_pow_nat m, hlam, Units.val_one, map_one, Units.val_one]
  have hC₀m_red : glReduceModPow p 2 r (by decide) (C₀ ^ m) = 1 := by
    rw [map_pow, hC₀_red, hCbar_pow]
  have hC₀mp : (C₀ ^ m) ^ p = 1 := by
    obtain ⟨y, hy, hyeq⟩ := (glReduceModPow_two_eq_iff_exists_pMultiple (C₀ ^ m) 1).mp
      (by simpa using hC₀m_red)
    rw [Units.val_one, one_mul] at hyeq
    apply Units.ext; rw [Units.val_pow_eq_pow_val, hyeq, Units.val_one]
    have hpow := one_add_add_pow_prime_mod_sq (p := p) (0 : Matrix (Fin r) (Fin r) (ZMod (p ^ 2)))
      y hy
    rw [add_zero, zero_pow (Fact.out : p.Prime).ne_zero, add_zero] at hpow
    have hsum1 : ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ZMod (p ^ 2)) •
        (0 : Matrix (Fin r) (Fin r) (ZMod (p ^ 2))) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [zero_pow (by have := (Finset.mem_Ico.mp hk).1; omega), smul_zero]
    have hsum2 : ∑ j ∈ Finset.range p, (0 : Matrix (Fin r) (Fin r) (ZMod (p ^ 2))) ^ j * y *
        0 ^ (p - 1 - j) = 0 := by
      rcases eq_or_ne (p - 1) 0 with h0 | hne
      · exfalso; have := (Fact.out : p.Prime).two_le; omega
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        by_cases hj0 : j = 0
        · subst hj0; rw [pow_zero, one_mul, Nat.sub_zero, zero_pow hne, mul_zero]
        · rw [zero_pow hj0, zero_mul, zero_mul]
    rw [hsum1, hsum2, add_zero, add_zero] at hpow; exact hpow
  rcases eq_or_ne m 1 with hm1 | hm_ne
  · refine ⟨1, by rw [one_pow], ?_⟩
    rw [map_one]; rw [hm1, pow_one] at hCbar_pow; exact hCbar_pow.symm
  · have hm2 : 1 < m := lt_of_le_of_ne hm_pos (Ne.symm hm_ne)
    have : Fact (1 < m) := ⟨hm2⟩
    have hcop : Nat.Coprime p m := by
      refine Nat.coprime_of_dvd fun q hqp hqdvd1 hqdvd2 ↦ ?_
      have hqd1 : q ∣ p ^ r := hqdvd1.trans (dvd_pow_self p (by omega))
      have hqd2 : q ∣ p ^ r - 1 + 1 := Nat.sub_add_cancel
        (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) ▸ hqd1
      exact hqp.not_dvd_one ((Nat.dvd_add_right hqdvd2).mp hqd2)
    let u := ZMod.unitOfCoprime p hcop
    let k := (u⁻¹).1.val
    have hpk : (p * k : ZMod m) = 1 := by
      have hv : (k : ZMod m) = (u⁻¹).1 := ZMod.natCast_zmod_val _
      change ((p : ZMod m) * (k : ZMod m)) = 1
      rw [hv]; exact ZMod.coe_unitOfCoprime p hcop ▸ Units.mul_inv u
    have hmod : (p * k) % m = 1 % m := by
      rw [← ZMod.natCast_eq_natCast_iff']; push_cast; exact hpk
    have hCbar_pk : Cbar ^ (p * k) = Cbar := by
      rw [← Nat.div_add_mod (p * k) m, pow_add, pow_mul, hCbar_pow, one_pow, one_mul, hmod,
        Nat.mod_eq_of_lt hm2, pow_one]
    refine ⟨(C₀ ^ p) ^ k, ?_, ?_⟩
    · calc ((C₀ ^ p) ^ k) ^ m
          = C₀ ^ (p * (k * m)) := by rw [← pow_mul, ← pow_mul]
        _ = (C₀ ^ m) ^ (p * k) := by rw [← pow_mul]; congr 1; ring
        _ = ((C₀ ^ m) ^ p) ^ k := by rw [pow_mul]
        _ = 1 := by rw [hC₀mp, one_pow]
    · rw [map_pow, map_pow, hC₀_red, ← pow_mul, hCbar_pk]

private noncomputable def blockDiagMatGL {R : Type*} [CommRing R] (n r : ℕ)
    (D : Fin (n + 1) → Matrix.GeneralLinearGroup (Fin r) R) :
    Matrix.GeneralLinearGroup (Fin ((n + 1) * r)) R where
  val := blockDiagMat n r fun i ↦ (D i : Matrix (Fin r) (Fin r) R)
  inv := blockDiagMat n r fun i ↦ ((D i)⁻¹ : Matrix (Fin r) (Fin r) R)
  val_inv := by rw [blockDiagMat_mul]; simp
  inv_val := by rw [blockDiagMat_mul]; simp

private lemma blockDiagMatGL_pow {R : Type*} [CommRing R] (n r : ℕ)
    (D : Fin (n + 1) → Matrix.GeneralLinearGroup (Fin r) R) (m : ℕ) :
    (blockDiagMatGL n r D ^ m : Matrix.GeneralLinearGroup (Fin ((n + 1) * r)) R).1 =
      blockDiagMat n r fun i ↦ (D i ^ m : Matrix.GeneralLinearGroup (Fin r) R).1 := by
  induction m with
  | zero => simp [blockDiagMatGL]
  | succ m ih =>
    rw [pow_succ, Units.val_mul, ih, show (blockDiagMatGL n r D).1 =
      blockDiagMat n r (fun i ↦ (D i).1) from rfl, blockDiagMat_mul]
    congr 1

private lemma gl_conj_eq_glReduceModPow {p N : ℕ} [Fact p.Prime]
    (x : Matrix (Fin N) (Fin N) (ZMod (p ^ 2))) (hx : IsPMultipleMatrix p x)
    (hinv : (1 + x) * (1 - x) = 1 ∧ (1 - x) * (1 + x) = 1)
    (g : Matrix.GeneralLinearGroup (Fin N) (ZMod (p ^ 2))) :
    let u : Matrix.GeneralLinearGroup (Fin N) (ZMod (p ^ 2)) := ⟨1 + x, 1 - x, hinv.1, hinv.2⟩
    glReduceModPow p 2 N (by decide) (u⁻¹ * g * u) = glReduceModPow p 2 N (by decide) g := by
  intro u
  have hu : glReduceModPow p 2 N (by decide) u = 1 := by
    ext i j; rw [glReduceModPow_apply_entry]
    change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ((1 + x) i j) = _
    rw [isPMultipleMatrix_def] at hx
    rcases hx i j with ⟨c, hc⟩
    rw [Matrix.add_apply, map_add, hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      add_zero]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [map_mul, map_mul, map_inv, hu, inv_one, one_mul, mul_one]

/-- Normalized mod-$p^2$ Borel matrix lift data extracted from a $\mathbb{Z}/p^2\mathbb{Z}$-lift
of $V_n(p^r)$ (`LiftingRepresentations.tex`, lines 331--365). -/
structure BorelLiftData (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (lam : (GaloisField p r)ˣ)
    (aMat : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod (p ^ 2))) where
  /-- Lift of $\overline{C} = \mathrm{fieldMulMatrixGL}(\lambda)$ of order dividing $p^r - 1$. -/
  C : Matrix.GeneralLinearGroup (Fin r) (ZMod (p ^ 2))
  hC_pow : C ^ (p ^ r - 1) = 1
  hC_red : glReduceModPow p 2 r (by decide) C = fieldMulMatrixGL p r hr lam
  /-- Normalized representation
  $\mathrm{SL}_2(p^r) \to \mathrm{GL}_{(n+1)r}(\mathbb{Z}/p^2\mathbb{Z})$. -/
  θ : SL2 p r →* Matrix.GeneralLinearGroup (Fin ((n + 1) * r)) (ZMod (p ^ 2))
  hθ_gamma : (θ (gammaSL p r lam) :
      Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod (p ^ 2))) =
    blockDiagMat n r fun i ↦
      (C ^ ((n : ℤ) - 2 * (i.1 : ℤ)) : Matrix.GeneralLinearGroup (Fin r) (ZMod (p ^ 2))).1
  /-- Mod-$p$ perturbation $Q \in M_{(n+1)r}(\mathbb{F}_p)$ for $b = \theta(\alpha) = a + p Q$. -/
  Q : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod p)
  hθ_alpha : (θ (alphaSL p r) :
      Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod (p ^ 2))) =
    aMat + pMulLift p Q

/-- Extract `BorelLiftData` from `LiftsModPow p 2 (polyRepFp p r n)` for any chosen lift `aMat`
of the Pascal block matrix (`LiftingRepresentations.tex`, lines 331--344). -/
theorem exists_borelLiftData {p r n : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (lam : (GaloisField p r)ˣ)
    (aMat : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod (p ^ 2)))
    (haMat : aMat.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) =
      blockKron n r (pascalMatrix (ZMod p) (n + 1)) 1)
    (hLift : LiftsModPow p 2 (polyRepFp p r n)) :
    Nonempty (BorelLiftData p r n hr lam aMat) := by
  classical
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  rw [liftsModPow_def] at hLift
  obtain ⟨W, _, _, hFree, hFin, ρW, hIso⟩ := hLift
  rw [isoRep_def] at hIso
  obtain ⟨e⟩ := hIso
  let N := (n + 1) * r
  let ι := Module.Free.ChooseBasisIndex (ZMod (p ^ 2)) W
  let b₀ := Module.Free.chooseBasis (ZMod (p ^ 2)) W
  have hcardι : Fintype.card ι = N := by
    rw [← QuotientModP.finrank_of_basis p 2 (by decide) b₀, e.toLinearEquiv.finrank_eq,
      finrank_zmod_polySpace p r n hr]
  let e₀ : W ≃ (ι → ZMod (p ^ 2)) := b₀.equivFun.toEquiv
  let _ : Fintype W := Fintype.ofEquiv (ι → ZMod (p ^ 2)) e₀.symm
  have hcardW : Fintype.card W = (p ^ 2) ^ N := by
    rw [Fintype.card_congr e₀, Fintype.card_fun, ZMod.card, hcardι]
  let bPoly := polySpaceZModBasis p r n hr
  have hv_ex : ∀ k : Fin N, ∃ w : W, QuotientModP.mk p (R := ZMod (p ^ 2)) w = e.symm (bPoly k) :=
    fun k ↦ QuotientModP.mk_surjective p (e.symm (bPoly k))
  choose v hv using hv_ex
  let L : (Fin N → ZMod (p ^ 2)) →ₗ[ZMod (p ^ 2)] W := Fintype.linearCombination (ZMod (p ^ 2)) v
  let M := LinearMap.range L
  have hstep : ∀ w : W, ∃ m ∈ M, ∃ u : W, w - m = (p : ZMod (p ^ 2)) • u := fun w ↦ by
    let ew := e (QuotientModP.mk p (R := ZMod (p ^ 2)) w)
    let c : Fin N → ZMod p := fun k ↦ bPoly.repr ew k
    let m : W := ∑ k : Fin N, ((c k).val : ZMod (p ^ 2)) • v k
    have hmM : m ∈ M := ⟨fun k ↦ ((c k).val : ZMod (p ^ 2)), by
      simp [L, Fintype.linearCombination_apply, m]⟩
    have hq : QuotientModP.mk p (R := ZMod (p ^ 2)) (w - m) = 0 := by
      rw [QuotientModP.mk_sub, sub_eq_zero]; apply e.injective
      have hm_mk : QuotientModP.mk p (R := ZMod (p ^ 2)) m =
          ∑ k : Fin N, c k • QuotientModP.mk p (R := ZMod (p ^ 2)) (v k) := by
        have hsum : ∀ (s : Finset (Fin N)) (f : Fin N → W),
            QuotientModP.mk p (R := ZMod (p ^ 2)) (∑ k ∈ s, f k) =
              ∑ k ∈ s, QuotientModP.mk p (R := ZMod (p ^ 2)) (f k) := fun s f ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        dsimp only [m]; rw [hsum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [QuotientModP.mk_smul]
      rw [hm_mk, map_sum]; simp only [map_smul, hv]
      change ew = ∑ k : Fin N, bPoly.repr ew k • e (e.symm (bPoly k))
      simp only [e.apply_symm_apply]
      exact (bPoly.sum_repr ew).symm
    rw [QuotientModP.mk_eq_zero_iff, mem_pTimesSubmodule_iff] at hq
    rcases hq with ⟨u, hu⟩
    exact ⟨m, hmM, u, hu.symm⟩
  have hsurj : Function.Surjective L := fun w ↦ by
    obtain ⟨m₁, hm₁, u, hu⟩ := hstep w
    obtain ⟨m₂, hm₂, u', hu'⟩ := hstep u
    have hu_eq : u = m₂ + (p : ZMod (p ^ 2)) • u' := eq_add_of_sub_eq' hu'
    have hw_eq : w = m₁ + (p : ZMod (p ^ 2)) • m₂ := by
      have hp2 : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) • u' = 0 := by
        rw [← Nat.cast_mul, ← pow_two p, ZMod.natCast_self, zero_smul]
      calc w = m₁ + (p : ZMod (p ^ 2)) • u := eq_add_of_sub_eq' hu
        _ = m₁ + (p : ZMod (p ^ 2)) • m₂ + ((p : ZMod (p ^ 2)) * p) • u' := by
            rw [hu_eq, smul_add, smul_smul]; abel
        _ = m₁ + (p : ZMod (p ^ 2)) • m₂ := by rw [hp2, add_zero]
    rw [hw_eq]; exact Submodule.add_mem M hm₁ (Submodule.smul_mem M _ hm₂)
  have hbij : Function.Bijective L := (Fintype.bijective_iff_surjective_and_card L).mpr
    ⟨hsurj, by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, hcardW]⟩
  let bW : Module.Basis (Fin N) (ZMod (p ^ 2)) W :=
    Module.Basis.ofEquivFun (LinearEquiv.ofBijective L hbij).symm
  have hbW_eq : ∀ k : Fin N, bW k = v k := fun k ↦ by
    dsimp only [bW]; rw [Module.Basis.coe_ofEquivFun]
    simp only [LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply]
    change L (Pi.single k 1) = v k
    simp [L, Fintype.linearCombination_apply]
  have hbW_mk : ∀ k : Fin N, QuotientModP.mk p (R := ZMod (p ^ 2)) (bW k) = e.symm (bPoly k) :=
    fun k ↦ by rw [hbW_eq, hv]
  let θ_hat : SL2 p r →* Matrix.GeneralLinearGroup (Fin N) (ZMod (p ^ 2)) :=
    { toFun := fun g ↦
        { val := (LinearMap.toMatrix bW bW (ρW g⁻¹))ᵀ
          inv := (LinearMap.toMatrix bW bW (ρW g))ᵀ
          val_inv := by rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_mul, ← map_mul,
            mul_inv_cancel, map_one, LinearMap.toMatrix_one, Matrix.transpose_one]
          inv_val := by rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_mul, ← map_mul,
            inv_mul_cancel, map_one, LinearMap.toMatrix_one, Matrix.transpose_one] }
      map_one' := Units.ext (by
        change (LinearMap.toMatrix bW bW (ρW (1 : SL2 p r)⁻¹))ᵀ = 1
        rw [inv_one, map_one, LinearMap.toMatrix_one, Matrix.transpose_one])
      map_mul' := fun g₁ g₂ ↦ Units.ext (by
        change (LinearMap.toMatrix bW bW (ρW (g₁ * g₂)⁻¹))ᵀ =
          (LinearMap.toMatrix bW bW (ρW g₁⁻¹))ᵀ * (LinearMap.toMatrix bW bW (ρW g₂⁻¹))ᵀ
        rw [_root_.mul_inv_rev, map_mul, Module.End.mul_eq_comp,
          LinearMap.toMatrix_comp bW bW bW, Matrix.transpose_mul]) }
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hθ_red : ∀ g : SL2 p r,
      (glReduceModPow p 2 N (by decide) (θ_hat g) : Matrix (Fin N) (Fin N) (ZMod p)) =
        (LinearMap.toMatrix bPoly bPoly (polyRepFp p r n g⁻¹))ᵀ := by
    intro g; ext i j
    rw [glReduceModPow_apply_entry]
    change π (((LinearMap.toMatrix bW bW (ρW g⁻¹))ᵀ) i j) =
      ((LinearMap.toMatrix bPoly bPoly (polyRepFp p r n g⁻¹))ᵀ) i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply,
      Matrix.transpose_apply, LinearMap.toMatrix_apply]
    have h1 : QuotientModP.mk p (R := ZMod (p ^ 2)) (ρW g⁻¹ (bW i)) =
        ∑ k : Fin N, π (bW.repr (ρW g⁻¹ (bW i)) k) •
          QuotientModP.mk p (R := ZMod (p ^ 2)) (bW k) := by
      have hsum := congrArg (QuotientModP.mk p (R := ZMod (p ^ 2)))
        (bW.sum_repr (ρW g⁻¹ (bW i))).symm
      have hsum_mk : ∀ (s : Finset (Fin N)) (f : Fin N → W),
          QuotientModP.mk p (R := ZMod (p ^ 2)) (∑ k ∈ s, f k) =
            ∑ k ∈ s, QuotientModP.mk p (R := ZMod (p ^ 2)) (f k) := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum, hsum_mk]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [QuotientModP.mk_smul, QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
      have hex := (castHom_zmodPow_eq_zero_iff (p := p) (s := 2) (by decide)
        (((π (bW.repr (ρW g⁻¹ (bW i)) k)).val : ZMod (p ^ 2)) -
          bW.repr (ρW g⁻¹ (bW i)) k)).mp (by
            rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self])
      obtain ⟨q, hq⟩ := hex
      exact ⟨(-q) • bW k, by rw [smul_smul, mul_neg, hq, neg_sub, sub_smul]⟩
    have h2 := LinearMap.congr_fun (e.isIntertwining' g⁻¹) (QuotientModP.mk p (R := ZMod (p ^ 2))
      (bW i))
    change e (quotientPrimeRep p ρW g⁻¹ (QuotientModP.mk p (R := ZMod (p ^ 2)) (bW i))) =
      polyRepFp p r n g⁻¹ (e (QuotientModP.mk p (R := ZMod (p ^ 2)) (bW i))) at h2
    rw [quotientPrimeRep_apply_mk, h1, map_sum, hbW_mk, e.apply_symm_apply] at h2
    have h2' : ∑ k : Fin N, π (bW.repr (ρW g⁻¹ (bW i)) k) • bPoly k =
        polyRepFp p r n g⁻¹ (bPoly i) := by
      simpa [map_smul, hbW_mk, e.apply_symm_apply] using h2
    have hj := congrArg (fun z ↦ (Finsupp.applyAddHom j) (bPoly.repr z)) h2'
    rw [map_sum, map_sum] at hj
    simp only [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hj
    exact hj
  obtain ⟨C, hC_pow, hC_red⟩ := exists_lift_fieldMulMatrixGL hr lam
  let c₀ := blockDiagMatGL n r fun i ↦ C ^ ((n : ℤ) - 2 * (i.1 : ℤ))
  have hc₀_pow : c₀ ^ (p ^ r - 1) = 1 := by
    apply Units.ext; rw [blockDiagMatGL_pow, Units.val_one]
    have hpow : ∀ i : Fin (n + 1),
        ((C ^ ((n : ℤ) - 2 * (i.1 : ℤ))) ^ (p ^ r - 1) :
          Matrix.GeneralLinearGroup (Fin r) (ZMod (p ^ 2))).1 = 1 := fun i ↦ by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hC_pow, one_zpow,
        Units.val_one]
    simp_rw [hpow, blockDiagMat_one]
  have hgam_pow : θ_hat (gammaSL p r lam) ^ (p ^ r - 1) = 1 := by
    rw [← map_pow]
    have hgam_sl : gammaSL p r lam ^ (p ^ r - 1) = 1 := by
      have : Fintype (GaloisField p r) := Fintype.ofFinite _
      have hlam : lam ^ (p ^ r - 1) = 1 := by
        have hc : Fintype.card (GaloisField p r)ˣ = p ^ r - 1 := by
          rw [Fintype.card_units, Fintype.card_eq_nat_card, GaloisField.card p r (by omega)]
        rw [← hc]; exact pow_card_eq_one
      apply Subtype.ext
      have hpow : ∀ m : ℕ, ((gammaSL p r lam ^ m : SL2 p r) :
          Matrix (Fin 2) (Fin 2) (GaloisField p r)) =
          !![(lam ^ m).1, 0; 0, ((lam⁻¹ ^ m)).1] := fun m ↦ by
        rw [gammaSL_pow, gammaSL_coe, inv_pow]
      rw [hpow, hlam, inv_pow, hlam, inv_one]; ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hgam_sl, map_one]
  have hgam_red : glReduceModPow p 2 N (by decide) (θ_hat (gammaSL p r lam)) =
      glReduceModPow p 2 N (by decide) c₀ := by
    ext u v
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective v
    have hlhs : (glReduceModPow p 2 N (by decide) (θ_hat (gammaSL p r lam)) :
        Matrix (Fin N) (Fin N) (ZMod p)) (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
        if i = j then ((fieldMulMatrixGL p r hr lam ^ ((n : ℤ) - 2 * (i.1 : ℤ)) :
          Matrix.GeneralLinearGroup (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)) a b
        else 0 := by
      have h := congrFun (congrFun (hθ_red (gammaSL p r lam))
        (finProdFinEquiv (i, a))) (finProdFinEquiv (j, b))
      simpa [bPoly, glReduceModPow_apply_entry] using
        h.trans (polyRepFp_gammaSL_inv_toMatrix_transpose p r n hr lam i j a b)
    have hrhs : (glReduceModPow p 2 N (by decide) c₀ :
        Matrix (Fin N) (Fin N) (ZMod p)) (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
        if i = j then ((fieldMulMatrixGL p r hr lam ^ ((n : ℤ) - 2 * (i.1 : ℤ)) :
          Matrix.GeneralLinearGroup (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)) a b
        else 0 := by
      rw [glReduceModPow_apply_entry]
      change π ((blockDiagMat n r fun k ↦ (C ^ ((n : ℤ) - 2 * (k.1 : ℤ))).1)
        (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))) = _
      have hb := congrFun (congrFun (blockEntry_blockDiagMat (R := ZMod (p ^ 2)) n r
        (fun k ↦ (C ^ ((n : ℤ) - 2 * (k.1 : ℤ))).1) i j) a) b
      rw [blockEntry_apply] at hb
      rw [hb]; split_ifs with hij
      · subst hij
        have hmz := map_zpow (glReduceModPow p 2 r (by decide)) C ((n : ℤ) - 2 * (i.1 : ℤ))
        rw [hC_red] at hmz
        have hpt := congrFun (congrFun (congrArg
          (fun M : Matrix.GeneralLinearGroup (Fin r) (ZMod p) ↦
            (M : Matrix (Fin r) (Fin r) (ZMod p))) hmz) a) b
        rw [glReduceModPow_apply_entry] at hpt
        exact hpt
      · simp
    exact hlhs.trans hrhs.symm
  have hndvd : ¬ p ∣ (p ^ r - 1) := by
    intro hd
    have h1 : p ∣ p ^ r - 1 + 1 := Nat.sub_add_cancel
      (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) ▸ dvd_pow_self p (Nat.ne_zero_of_lt hr)
    exact (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_right hd).mp h1)
  obtain ⟨y, hy, hyeq⟩ := (glReduceModPow_two_eq_iff_exists_pMultiple
    (θ_hat (gammaSL p r lam)) c₀).mp hgam_red
  obtain ⟨x, hx, hinv1, hinv2, hconj⟩ := exists_conj_one_add_pMultiple_eq hndvd c₀
    (θ_hat (gammaSL p r lam)) hc₀_pow hgam_pow ⟨y, hy, hyeq⟩
  let u : Matrix.GeneralLinearGroup (Fin N) (ZMod (p ^ 2)) := ⟨1 + x, 1 - x, hinv1, hinv2⟩
  let θ' : SL2 p r →* Matrix.GeneralLinearGroup (Fin N) (ZMod (p ^ 2)) :=
    { toFun := fun g ↦ u⁻¹ * θ_hat g * u
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp only [map_mul]; group }
  have hθ'_gamma : (θ' (gammaSL p r lam) : Matrix (Fin N) (Fin N) (ZMod (p ^ 2))) = c₀.1 := by
    change (1 - x) * (θ_hat (gammaSL p r lam) : Matrix (Fin N) (Fin N) (ZMod (p ^ 2))) * (1 + x) =
      c₀.1
    exact hconj
  have hθ'_alpha_red : (θ' (alphaSL p r) : Matrix (Fin N) (Fin N) (ZMod (p ^ 2))).map π =
      blockKron n r (pascalMatrix (ZMod p) (n + 1)) 1 := by
    have hc := gl_conj_eq_glReduceModPow x hx ⟨hinv1, hinv2⟩ (θ_hat (alphaSL p r))
    change glReduceModPow p 2 N (by decide) (θ' (alphaSL p r)) = _ at hc
    ext s t
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective s
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective t
    have hpt := congrFun (congrFun (congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin N) (ZMod p) ↦
        (M : Matrix (Fin N) (Fin N) (ZMod p))) hc)
      (finProdFinEquiv (i, a))) (finProdFinEquiv (j, b))
    rw [glReduceModPow_apply_entry, glReduceModPow_apply_entry] at hpt
    have htr := congrFun (congrFun (hθ_red (alphaSL p r))
      (finProdFinEquiv (i, a))) (finProdFinEquiv (j, b))
    rw [glReduceModPow_apply_entry] at htr
    have hpa := polyRepFp_alphaSL_inv_toMatrix_transpose p r n hr i j a b
    have hkr := congrFun (congrFun (blockEntry_blockKron (R := ZMod p) n r
      (pascalMatrix (ZMod p) (n + 1)) 1 i j) a) b
    rw [blockEntry_apply, pascalMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      at hkr
    simp only [Matrix.map_apply]
    rw [show π ((θ' (alphaSL p r) : Matrix (Fin N) (Fin N) (ZMod (p ^ 2)))
        (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))) = _ from hpt]
    rw [show π ((θ_hat (alphaSL p r) : Matrix (Fin N) (Fin N) (ZMod (p ^ 2)))
        (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))) = _ from htr]
    dsimp only [bPoly]
    rw [hpa, hkr]
    by_cases hab : a = b <;> simp [hab]
  have hmult : IsPMultipleMatrix p ((θ' (alphaSL p r) : Matrix (Fin N) (Fin N) (ZMod (p ^ 2))) -
      aMat) := by
    rw [isPMultipleMatrix_def]; intro i j
    have h0 : π (((θ' (alphaSL p r) : Matrix (Fin N) (Fin N) (ZMod (p ^ 2))) - aMat) i j) = 0 := by
      rw [Matrix.sub_apply, map_sub]
      have h1 := congrFun (congrFun hθ'_alpha_red i) j
      have h2 := congrFun (congrFun haMat i) j
      simp only [Matrix.map_apply] at h1 h2
      rw [h1, h2, sub_self]
    obtain ⟨z, hz⟩ := (castHom_zmodPow_eq_zero_iff (p := p) (s := 2) (by decide) _).mp h0
    exact ⟨z, hz.symm⟩
  obtain ⟨Q, hQ⟩ := exists_pMulLift_eq p hmult
  exact ⟨⟨C, hC_pow, hC_red, θ', hθ'_gamma, Q, eq_add_of_sub_eq' hQ⟩⟩

/-- Canonical specialization of `exists_borelLiftData` to `aMat = 1 + a₀` with
`a₀ = blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1`. -/
theorem exists_borelLiftData_pascal {p r n : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (lam : (GaloisField p r)ˣ) (hLift : LiftsModPow p 2 (polyRepFp p r n)) :
    Nonempty (BorelLiftData p r n hr lam
      (1 + blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1)) := by
  refine exists_borelLiftData hr lam _ ?_ hLift
  apply blockEntry_ext; intro i j; ext a b
  rw [blockEntry_apply, Matrix.map_apply, blockEntry_blockKron, pascalMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.add_apply, map_add]
  have h1 : (1 : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod (p ^ 2)))
      (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      if i = j ∧ a = b then 1 else 0 := by
    have hbe := congrFun (congrFun (blockEntry_one (R := ZMod (p ^ 2)) n r i j) a) b
    rw [blockEntry_apply] at hbe
    rw [hbe]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have h2 : blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1
      (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      if a = b then pascalSubOne (ZMod (p ^ 2)) (n + 1) i j else 0 := by
    have hbk := congrFun (congrFun (blockEntry_blockKron (R := ZMod (p ^ 2)) n r
      (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1 i j) a) b
    rw [blockEntry_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hbk
    rw [hbk]; by_cases hab : a = b <;> simp [hab]
  rw [h1, h2, pascalSubOne_apply]
  by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]

private lemma map_blockKron_pascalSubOne (p n r : ℕ) [Fact p.Prime] :
    (blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1).map
      (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) =
      blockKron n r (pascalSubOne (ZMod p) (n + 1)) 1 := by
  apply blockEntry_ext; intro i j; ext a b
  rw [blockEntry_apply, Matrix.map_apply, blockEntry_blockKron, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hbk := congrFun (congrFun (blockEntry_blockKron (R := ZMod (p ^ 2)) n r
    (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1 i j) a) b
  rw [blockEntry_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hbk
  rw [hbk]; by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij, pascalSubOne_apply]

private lemma map_pascal_pow (p n r k : ℕ) [Fact p.Prime] :
    ((blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1 ^ k).map
      (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))) =
      blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ k) 1 := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, blockKron_one_one]
    ext i j; simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ _ k, pow_succ _ k, Matrix.map_mul, ih, map_blockKron_pascalSubOne,
      blockKron_one_mul]

private lemma blockEntry_sum {R ι : Type*} [AddCommMonoid R] (n r : ℕ) (s : Finset ι)
    (f : ι → Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) (i j : Fin (n + 1)) :
    blockEntry n r (∑ x ∈ s, f x) i j = ∑ x ∈ s, blockEntry n r (f x) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, blockEntry_add, ih]

/-- Master row-$0$ equation from `(1 + a₀ + q)^p = 1` (`LiftingRepresentations.tex`, `(4.1.2)`). -/
theorem BorelLiftData.orderP_row0 {p r n : ℕ} [Fact p.Prime] {hr : 1 ≤ r}
    {lam : (GaloisField p r)ˣ}
    (D : BorelLiftData p r n hr lam
      (1 + blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1))
    (j : Fin (n + 1)) :
    ∑ k : Fin (n + 1), blockEntry n r D.Q 0 k *
      (((pascalSubOne (ZMod p) (n + 1) ^ (p - 1)) k j : ZMod p) •
        (1 : Matrix (Fin r) (Fin r) (ZMod p))) = 0 := by
  classical
  let a₀ := blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1
  let q := pMulLift p D.Q
  have hbp : (1 + a₀ + q) ^ p = 1 := by
    rw [← D.hθ_alpha, ← Units.val_pow_eq_pow_val, ← map_pow, alphaSL_pow_prime, map_one,
      Units.val_one]
  have hpow := one_add_add_pow_prime_mod_sq (p := p) a₀ q (pMulLift_isPMultipleMatrix p D.Q)
  rw [hbp, add_assoc (1 : Matrix _ _ _) _ _, add_assoc (1 : Matrix _ _ _) _ _] at hpow
  have hzero : ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k + a₀ ^ p +
      ∑ u ∈ Finset.range p, a₀ ^ u * q * a₀ ^ (p - 1 - u) = 0 :=
    add_eq_left.mp hpow.symm
  have hrow0 : ∀ (k : ℕ) (hk : 1 ≤ k), blockEntry n r (a₀ ^ k) 0 j = 0 := fun k hk ↦ by
    dsimp only [a₀]; rw [blockKron_one_pow, blockEntry_blockKron,
      pascalSubOne_pow_eq_zero_of_lt _ _ _ 0 j (by simp; omega), zero_smul]
  have hbe := congrArg (fun M ↦ blockEntry n r M 0 j) hzero
  simp only [blockEntry_add, blockEntry_zero] at hbe
  have hsum1 : blockEntry n r (∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k)
      0 j = 0 := by
    have hsm : ∀ s : Finset ℕ, (∀ k ∈ s, 1 ≤ k) →
        blockEntry n r (∑ k ∈ s, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k) 0 j = 0 := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, blockEntry_add, blockEntry_smul,
          hrow0 a (hs a (Finset.mem_insert_self a s)), smul_zero, zero_add]
        exact ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
    exact hsm _ fun k hk ↦ (Finset.mem_Ico.mp hk).1
  rw [hsum1, hrow0 p (Nat.Prime.one_lt Fact.out).le, zero_add, zero_add] at hbe
  have hsum2 : ∑ u ∈ Finset.range p, a₀ ^ u * q * a₀ ^ (p - 1 - u) =
      pMulLift p (∑ u ∈ Finset.range p,
        blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ u) 1 * D.Q *
          blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ (p - 1 - u)) 1) := by
    rw [pMulLift_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [q]
    rw [mul_pMulLift_left, pMulLift_mul_right, map_pascal_pow, map_pascal_pow]
  rw [hsum2, pMulLift_blockEntry, blockEntry_sum] at hbe
  have hfp := pMulLift_inj p (hbe.trans (pMulLift_zero p).symm)
  let abar := blockKron n r (pascalSubOne (ZMod p) (n + 1)) 1
  have hu0 : ∀ u ∈ Finset.range p, u ≠ 0 →
      blockEntry n r (blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ u) 1 * D.Q *
        blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ (p - 1 - u)) 1) 0 j = 0 := by
    intro u _ hu0
    rw [blockEntry_mul]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [blockEntry_mul]
    have hl : (∑ y : Fin (n + 1),
        blockEntry n r (blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ u) 1) 0 y *
          blockEntry n r D.Q y x) = 0 := Finset.sum_eq_zero fun y _ ↦ by
      rw [blockEntry_blockKron, pascalSubOne_pow_eq_zero_of_lt _ _ _ 0 y (by simp; omega),
        zero_smul, zero_mul]
    rw [hl, zero_mul]
  rw [Finset.sum_eq_single 0 (fun u hu hne ↦ hu0 u hu hne)
    (fun h0 ↦ absurd (Finset.mem_range.mpr (Fact.out : p.Prime).pos) h0)] at hfp
  simp only [pow_zero, Nat.sub_zero, blockKron_one_one, one_mul] at hfp
  rw [blockEntry_mul] at hfp
  simpa only [blockEntry_blockKron] using hfp

/-- Master row-$1$ equation from `(1 + a₀ + q)^p = 1` (`LiftingRepresentations.tex`, `(4.1.2)`). -/
theorem BorelLiftData.orderP_row1 {p r n : ℕ} [Fact p.Prime] {hr : 1 ≤ r}
    {lam : (GaloisField p r)ˣ}
    (D : BorelLiftData p r n hr lam
      (1 + blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1))
    (hn : 1 ≤ n) (j : Fin (n + 1)) :
    (if j = 0 then (1 : Matrix (Fin r) (Fin r) (ZMod p)) else 0) +
      (∑ k : Fin (n + 1), blockEntry n r D.Q 0 k *
        (((pascalSubOne (ZMod p) (n + 1) ^ (p - 2)) k j : ZMod p) •
          (1 : Matrix (Fin r) (Fin r) (ZMod p)))) +
      (∑ k : Fin (n + 1), blockEntry n r D.Q 1 k *
        (((pascalSubOne (ZMod p) (n + 1) ^ (p - 1)) k j : ZMod p) •
          (1 : Matrix (Fin r) (Fin r) (ZMod p)))) = 0 := by
  classical
  let i1 : Fin (n + 1) := ⟨1, Nat.lt_succ_of_le hn⟩
  let a₀ := blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1
  let q := pMulLift p D.Q
  have hbp : (1 + a₀ + q) ^ p = 1 := by
    rw [← D.hθ_alpha, ← Units.val_pow_eq_pow_val, ← map_pow, alphaSL_pow_prime, map_one,
      Units.val_one]
  have hpow := one_add_add_pow_prime_mod_sq (p := p) a₀ q (pMulLift_isPMultipleMatrix p D.Q)
  rw [hbp, add_assoc (1 : Matrix _ _ _) _ _, add_assoc (1 : Matrix _ _ _) _ _] at hpow
  have hzero : ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k + a₀ ^ p +
      ∑ u ∈ Finset.range p, a₀ ^ u * q * a₀ ^ (p - 1 - u) = 0 :=
    add_eq_left.mp hpow.symm
  have hrow1 : ∀ (k : ℕ) (hk : 2 ≤ k), blockEntry n r (a₀ ^ k) i1 j = 0 := fun k hk ↦ by
    dsimp only [a₀]; rw [blockKron_one_pow, blockEntry_blockKron,
      pascalSubOne_pow_eq_zero_of_lt _ _ _ i1 j (by simp [i1]; omega), zero_smul]
  have hbe := congrArg (fun M ↦ blockEntry n r M i1 j) hzero
  simp only [blockEntry_add, blockEntry_zero] at hbe
  have hsum1 : blockEntry n r (∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k)
      i1 j = pMulLift p (if j = 0 then (1 : Matrix (Fin r) (Fin r) (ZMod p)) else 0) := by
    have hsplit : ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k =
        (Nat.choose p 1 : ZMod (p ^ 2)) • a₀ ^ 1 +
          ∑ k ∈ Finset.Ico 2 p, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, (Fact.out : p.Prime).one_lt⟩)]
      exact congrArg (_ + ·) (Finset.sum_congr
        (by ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega) fun _ _ ↦ rfl)
    have hrest : blockEntry n r (∑ k ∈ Finset.Ico 2 p, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k)
        i1 j = 0 := by
      have hsm : ∀ s : Finset ℕ, (∀ k ∈ s, 2 ≤ k) →
          blockEntry n r (∑ k ∈ s, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k) i1 j = 0 := by
        intro s hs; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, blockEntry_add, blockEntry_smul,
            hrow1 a (hs a (Finset.mem_insert_self a s)), smul_zero, zero_add]
          exact ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      exact hsm _ fun k hk ↦ (Finset.mem_Ico.mp hk).1
    rw [hsplit, blockEntry_add, hrest, add_zero, Nat.choose_one_right, pow_one,
      Nat.cast_smul_eq_nsmul, show (p : ℕ) • a₀ = (p : ZMod (p ^ 2)) • a₀ from
        (Nat.cast_smul_eq_nsmul _ _ _).symm,
      p_smul_eq_pMulLift, pMulLift_blockEntry, map_blockKron_pascalSubOne, blockEntry_blockKron]
    congr 1
    by_cases hj : j = 0
    · subst hj; simp [i1, pascalSubOne_apply]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      rw [pascalSubOne_apply_of_le _ (by simp [i1]; omega), zero_smul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
  rw [hsum1, hrow1 p (Fact.out : p.Prime).two_le, add_zero] at hbe
  have hsum2 : ∑ u ∈ Finset.range p, a₀ ^ u * q * a₀ ^ (p - 1 - u) =
      pMulLift p (∑ u ∈ Finset.range p,
        blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ u) 1 * D.Q *
          blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ (p - 1 - u)) 1) := by
    rw [pMulLift_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [q]
    rw [mul_pMulLift_left, pMulLift_mul_right, map_pascal_pow, map_pascal_pow]
  rw [hsum2, pMulLift_blockEntry, blockEntry_sum, ← pMulLift_add] at hbe
  have hfp := pMulLift_inj p (hbe.trans (pMulLift_zero p).symm)
  have hu2 : ∀ u ∈ Finset.range p, u ≠ 0 → u ≠ 1 →
      blockEntry n r (blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ u) 1 * D.Q *
        blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ (p - 1 - u)) 1) i1 j = 0 := by
    intro u _ hu0 hu1
    have hu2 : 2 ≤ u := by omega
    rw [blockEntry_mul]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [blockEntry_mul]
    have hl : (∑ y : Fin (n + 1),
        blockEntry n r (blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ u) 1) i1 y *
          blockEntry n r D.Q y x) = 0 := Finset.sum_eq_zero fun y _ ↦ by
      rw [blockEntry_blockKron, pascalSubOne_pow_eq_zero_of_lt _ _ _ i1 y (by simp [i1]; omega),
        zero_smul, zero_mul]
    rw [hl, zero_mul]
  have hp2 := (Fact.out : p.Prime).two_le
  have h01 : (∑ u ∈ Finset.range p,
      blockEntry n r (blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ u) 1 * D.Q *
        blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ (p - 1 - u)) 1) i1 j) =
      blockEntry n r (D.Q * blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ (p - 1)) 1) i1 j +
      blockEntry n r (blockKron n r (pascalSubOne (ZMod p) (n + 1)) 1 * D.Q *
        blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ (p - 2)) 1) i1 j := by
    rw [Finset.sum_eq_add_of_mem 0 1 (Finset.mem_range.mpr (by omega))
      (Finset.mem_range.mpr (by omega)) (by decide)]
    · simp only [pow_zero, pow_one, Nat.sub_zero, blockKron_one_one, one_mul,
        show p - 1 - 1 = p - 2 by omega]
    · intro u hu hne; exact hu2 u hu hne.1 hne.2
  rw [h01] at hfp
  have hterm0 : blockEntry n r
      (D.Q * blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ (p - 1)) 1) i1 j =
      ∑ k : Fin (n + 1), blockEntry n r D.Q i1 k *
        (((pascalSubOne (ZMod p) (n + 1) ^ (p - 1)) k j : ZMod p) •
          (1 : Matrix (Fin r) (Fin r) (ZMod p))) := by
    rw [blockEntry_mul]; simp only [blockEntry_blockKron]
  have hterm1 : blockEntry n r
      (blockKron n r (pascalSubOne (ZMod p) (n + 1)) 1 * D.Q *
        blockKron n r (pascalSubOne (ZMod p) (n + 1) ^ (p - 2)) 1) i1 j =
      ∑ k : Fin (n + 1), blockEntry n r D.Q 0 k *
        (((pascalSubOne (ZMod p) (n + 1) ^ (p - 2)) k j : ZMod p) •
          (1 : Matrix (Fin r) (Fin r) (ZMod p))) := by
    simp_rw [blockEntry_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [blockEntry_blockKron]
    have hsumy : (∑ y : Fin (n + 1),
        blockEntry n r (blockKron n r (pascalSubOne (ZMod p) (n + 1)) 1) i1 y *
          blockEntry n r D.Q y k) = blockEntry n r D.Q 0 k := by
      rw [Finset.sum_eq_single 0]
      · rw [blockEntry_blockKron, pascalSubOne_apply_of_lt _ (by simp [i1])]
        simp [i1]
      · intro y _ hy0
        have hypos : 0 < y.1 := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
        rw [blockEntry_blockKron, pascalSubOne_apply_of_le _ (by simp [i1]; omega), zero_smul,
          zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsumy]
  have hi1_eq : i1 = 1 := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  rw [hterm0, hterm1, hi1_eq] at hfp
  rw [add_comm (∑ k : Fin (n + 1), blockEntry n r D.Q 1 k *
    (((pascalSubOne (ZMod p) (n + 1) ^ (p - 1)) k j : ZMod p) •
      (1 : Matrix (Fin r) (Fin r) (ZMod p)))), ← add_assoc] at hfp
  exact hfp

/-- Master Frobenius mode-$0$ commutator equation for $[b, b^c]_{i, j} = 0$ when $i \le j + 1$
(`LiftingRepresentations.tex`, `(4.1.3)`). -/
theorem BorelLiftData.pi0_commutator {p r n : ℕ} [Fact p.Prime] {hr : 1 ≤ r}
    {lam : (GaloisField p r)ˣ}
    (D : BorelLiftData p r n hr lam
      (1 + blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1))
    {i j : Fin (n + 1)} (hij : i.1 ≤ j.1 + 1) :
    let qbar := fun u v ↦ pi0 p r hr (blockEntry n r D.Q u v)
    let abar := pascalSubOne (ZMod p) (n + 1)
    let lpow : ℤ → GaloisField p r := fun e ↦ ((lam ^ e : (GaloisField p r)ˣ) : GaloisField p r)
    ∑ k : Fin (n + 1),
      ( algebraMap (ZMod p) (GaloisField p r) (abar k j) * lpow (2 * ((k : ℤ) - j)) * qbar i k
      + algebraMap (ZMod p) (GaloisField p r) (abar i k) * lpow (2 * ((k : ℤ) - j)) * qbar k j
      - algebraMap (ZMod p) (GaloisField p r) (abar i k) * lpow (2 * ((i : ℤ) - k)) * qbar k j
      - algebraMap (ZMod p) (GaloisField p r) (abar k j) * lpow (2 * ((i : ℤ) - k)) *
          qbar i k ) = 0 := by
  classical
  let a₀ := blockKron n r (pascalSubOne (ZMod (p ^ 2)) (n + 1)) 1
  let q := pMulLift p D.Q
  let c : (Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod (p ^ 2)))ˣ :=
    { val := (D.θ (gammaSL p r lam)).1
      inv := (D.θ (gammaSL p r lam)⁻¹).1
      val_inv := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      inv_val := by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one] }
  have hc_val : c.1 = blockDiagMat n r fun u ↦ (D.C ^ ((n : ℤ) - 2 * (u.1 : ℤ))).1 := D.hθ_gamma
  have hcinv_val : c⁻¹.1 = blockDiagMat n r fun u ↦ (D.C ^ (-((n : ℤ) - 2 * (u.1 : ℤ)))).1 := by
    let B := blockDiagMat n r fun u ↦ (D.C ^ (-((n : ℤ) - 2 * (u.1 : ℤ)))).1
    have hmul : c.1 * B = 1 := by
      rw [hc_val, blockDiagMat_mul]
      simp [← Units.val_mul, ← zpow_add]
    calc c⁻¹.1 = c⁻¹.1 * (c.1 * B) := by rw [hmul, mul_one]
      _ = (c⁻¹ * c).1 * B := by rw [← Matrix.mul_assoc, Units.val_mul]
      _ = B := by rw [inv_mul_cancel, Units.val_one, one_mul]
  have hcomm_sl : Commute (alphaSL p r)
      ((gammaSL p r lam)⁻¹ * alphaSL p r * gammaSL p r lam) := by
    have h1 := gammaSL_inv_pow_mul_alphaSL_mul_gammaSL_pow p r lam 1
    rw [pow_one, pow_one] at h1
    have ha : alphaSL p r = sl2L p r 1 := Subtype.ext (by rw [alphaSL_coe, sl2L_coe])
    rw [commute_iff_eq, h1, ha, sl2L_mul, sl2L_mul, add_comm]
  have hcomm_b : (1 + a₀ + q) * (c⁻¹.1 * (1 + a₀ + q) * c.1) -
      (c⁻¹.1 * (1 + a₀ + q) * c.1) * (1 + a₀ + q) = 0 := by
    have hθ := congrArg (fun g : Matrix.GeneralLinearGroup (Fin ((n + 1) * r)) (ZMod (p ^ 2)) ↦
        (g : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod (p ^ 2))))
      (hcomm_sl.map D.θ).eq
    simp only [map_mul, Units.val_mul] at hθ
    change (D.θ (alphaSL p r)).1 * (c⁻¹.1 * (D.θ (alphaSL p r)).1 * c.1) =
      (c⁻¹.1 * (D.θ (alphaSL p r)).1 * c.1) * (D.θ (alphaSL p r)).1 at hθ
    rw [D.hθ_alpha] at hθ
    exact sub_eq_zero.mpr (by simpa only [← add_assoc] using hθ)
  have hcc := commutator_conj_mod_sq a₀ q c (pMulLift_isPMultipleMatrix p D.Q)
  rw [hcomm_b] at hcc
  have hbe := congrArg (fun M ↦ blockEntry n r M i j) hcc.symm
  simp only [blockEntry_zero, blockEntry_sub, blockEntry_add] at hbe
  have ha₀_strict : ∀ u v : Fin (n + 1), u.1 ≤ v.1 → blockEntry n r a₀ u v = 0 := fun u v huv ↦ by
    dsimp only [a₀]; rw [blockEntry_blockKron, pascalSubOne_apply_of_le _ huv, zero_smul]
  have ha₀c_strict : ∀ u v : Fin (n + 1), u.1 ≤ v.1 →
      blockEntry n r (c⁻¹.1 * a₀ * c.1) u v = 0 := fun u v huv ↦ by
    rw [Matrix.mul_assoc, hcinv_val, hc_val, blockEntry_blockDiagMat_mul,
      blockEntry_mul_blockDiagMat, ha₀_strict u v huv, zero_mul, mul_zero]
  have ha1 : blockEntry n r (a₀ * (c⁻¹.1 * a₀ * c.1)) i j = 0 := by
    rw [blockEntry_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 ≤ k.1
    · rw [ha₀_strict i k hik, zero_mul]
    · rw [ha₀c_strict k j (by omega), mul_zero]
  have ha2 : blockEntry n r ((c⁻¹.1 * a₀ * c.1) * a₀) i j = 0 := by
    rw [blockEntry_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 ≤ k.1
    · rw [ha₀c_strict i k hik, zero_mul]
    · rw [ha₀_strict k j (by omega), mul_zero]
  rw [ha1, ha2, zero_add, zero_add] at hbe
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let Cbar := fieldMulMatrixGL p r hr lam
  have hCred : D.C.1.map π = Cbar.1 := by
    have hm := congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin r) (ZMod p) ↦ (M : Matrix (Fin r) (Fin r) (ZMod p)))
      D.hC_red
    ext a b; rw [Matrix.map_apply]
    have hpt := congrFun (congrFun hm a) b
    rw [glReduceModPow_apply_entry] at hpt
    exact hpt
  have hCpow : ∀ e : ℤ, ((D.C ^ e : Matrix.GeneralLinearGroup (Fin r) (ZMod (p ^ 2))).1).map π =
      (Cbar ^ e : Matrix.GeneralLinearGroup (Fin r) (ZMod p)).1 := fun e ↦ by
    have hm := congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin r) (ZMod p) ↦ (M : Matrix (Fin r) (Fin r) (ZMod p)))
      (map_zpow (glReduceModPow p 2 r (by decide)) D.C e)
    rw [D.hC_red] at hm
    ext a b; rw [Matrix.map_apply]
    have hpt := congrFun (congrFun hm a) b
    rw [glReduceModPow_apply_entry] at hpt
    exact hpt
  have hc_red : c.1.map π =
      blockDiagMat n r fun u ↦ (Cbar ^ ((n : ℤ) - 2 * (u.1 : ℤ))).1 := by
    rw [hc_val]; apply blockEntry_ext; intro u v; ext a b
    rw [blockEntry_apply, Matrix.map_apply]
    have hb := congrFun (congrFun (blockEntry_blockDiagMat (R := ZMod (p ^ 2)) n r
      (fun w ↦ (D.C ^ ((n : ℤ) - 2 * (w.1 : ℤ))).1) u v) a) b
    have hb' := congrFun (congrFun (blockEntry_blockDiagMat (R := ZMod p) n r
      (fun w ↦ (Cbar ^ ((n : ℤ) - 2 * (w.1 : ℤ))).1) u v) a) b
    rw [blockEntry_apply] at hb hb'
    rw [hb, blockEntry_apply, hb']
    split_ifs with huv
    · subst huv; exact congrFun (congrFun (hCpow _) a) b
    · simp
  have hcinv_red : c⁻¹.1.map π =
      blockDiagMat n r fun u ↦ (Cbar ^ (-((n : ℤ) - 2 * (u.1 : ℤ)))).1 := by
    rw [hcinv_val]; apply blockEntry_ext; intro u v; ext a b
    rw [blockEntry_apply, Matrix.map_apply]
    have hb := congrFun (congrFun (blockEntry_blockDiagMat (R := ZMod (p ^ 2)) n r
      (fun w ↦ (D.C ^ (-((n : ℤ) - 2 * (w.1 : ℤ)))).1) u v) a) b
    have hb' := congrFun (congrFun (blockEntry_blockDiagMat (R := ZMod p) n r
      (fun w ↦ (Cbar ^ (-((n : ℤ) - 2 * (w.1 : ℤ)))).1) u v) a) b
    rw [blockEntry_apply] at hb hb'
    rw [hb, blockEntry_apply, hb']
    split_ifs with huv
    · subst huv; exact congrFun (congrFun (hCpow _) a) b
    · simp
  let abarB := blockKron n r (pascalSubOne (ZMod p) (n + 1)) 1
  let cbar := blockDiagMat n r fun u ↦ (Cbar ^ ((n : ℤ) - 2 * (u.1 : ℤ))).1
  let cbarInv := blockDiagMat n r fun u ↦ (Cbar ^ (-((n : ℤ) - 2 * (u.1 : ℤ)))).1
  have ha₀_red : a₀.map π = abarB := map_blockKron_pascalSubOne p n r
  have hac_red : (c⁻¹.1 * a₀ * c.1).map π = cbarInv * abarB * cbar := by
    rw [Matrix.map_mul, Matrix.map_mul, hcinv_red, ha₀_red, hc_red]
  have hqc_eq : c⁻¹.1 * q * c.1 = pMulLift p (cbarInv * D.Q * cbar) := by
    rw [Matrix.mul_assoc, pMulLift_mul_right, mul_pMulLift_left, hc_red, hcinv_red,
      Matrix.mul_assoc]
  have he1 : q * (c⁻¹.1 * a₀ * c.1) = pMulLift p (D.Q * (cbarInv * abarB * cbar)) := by
    rw [pMulLift_mul_right, hac_red]
  have he2 : a₀ * (c⁻¹.1 * q * c.1) = pMulLift p (abarB * (cbarInv * D.Q * cbar)) := by
    rw [hqc_eq, mul_pMulLift_left, ha₀_red]
  have he3 : (c⁻¹.1 * a₀ * c.1) * q = pMulLift p ((cbarInv * abarB * cbar) * D.Q) := by
    rw [mul_pMulLift_left, hac_red]
  have he4 : (c⁻¹.1 * q * c.1) * a₀ = pMulLift p ((cbarInv * D.Q * cbar) * abarB) := by
    rw [hqc_eq, pMulLift_mul_right, ha₀_red]
  rw [he1, he2, he3, he4] at hbe
  simp_rw [pMulLift_blockEntry, ← pMulLift_add, ← pMulLift_sub] at hbe
  have hZ := pMulLift_inj p (hbe.trans (pMulLift_zero p).symm)
  have hpi := congrArg (pi0 p r hr) hZ
  rw [map_zero, map_sub, map_add, map_add] at hpi
  rw [blockEntry_mul, blockEntry_mul, blockEntry_mul, blockEntry_mul, map_sum, map_sum, map_sum,
    map_sum] at hpi
  have hpi_sum : ∑ k : Fin (n + 1),
      ( pi0 p r hr (blockEntry n r D.Q i k * blockEntry n r (cbarInv * abarB * cbar) k j)
      + pi0 p r hr (blockEntry n r abarB i k * blockEntry n r (cbarInv * D.Q * cbar) k j)
      - pi0 p r hr (blockEntry n r (cbarInv * abarB * cbar) i k * blockEntry n r D.Q k j)
      - pi0 p r hr (blockEntry n r (cbarInv * D.Q * cbar) i k *
          blockEntry n r abarB k j) ) = 0 := by
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_add_eq_sub_sub] using hpi
  rw [← hpi_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc_blk : ∀ u v, blockEntry n r (cbarInv * abarB * cbar) u v =
      (pascalSubOne (ZMod p) (n + 1) u v) •
        (1 * ((Cbar ^ (2 * ((u : ℤ) - v)) :
          Matrix.GeneralLinearGroup (Fin r) (ZMod p)).1)) := fun u v ↦ by
    rw [Matrix.mul_assoc, blockEntry_blockDiagMat_mul, blockEntry_mul_blockDiagMat,
      blockEntry_blockKron, smul_mul_assoc, mul_smul_comm, one_mul,
      ← Units.val_mul, ← zpow_add, one_mul]
    congr 2; ring_nf
  have hqc_blk : ∀ u v, blockEntry n r (cbarInv * D.Q * cbar) u v =
      (Cbar ^ (-((n : ℤ) - 2 * (u.1 : ℤ)))).1 * blockEntry n r D.Q u v *
        (Cbar ^ ((n : ℤ) - 2 * (v.1 : ℤ))).1 := fun u v ↦ by
    rw [Matrix.mul_assoc, blockEntry_blockDiagMat_mul, blockEntry_mul_blockDiagMat,
      ← Matrix.mul_assoc]
  have hp1 : pi0 p r hr (blockEntry n r D.Q i k * blockEntry n r (cbarInv * abarB * cbar) k j) =
      algebraMap (ZMod p) (GaloisField p r) (pascalSubOne (ZMod p) (n + 1) k j) *
        ((lam ^ (2 * ((k : ℤ) - j)) : (GaloisField p r)ˣ) : GaloisField p r) *
        pi0 p r hr (blockEntry n r D.Q i k) := by
    rw [hc_blk k j, one_mul, mul_smul_comm, map_smul, Algebra.smul_def]
    have h0 := pi0_fieldMulMatrixGL_zpow_mul p r hr lam 0 (2 * ((k : ℤ) - j))
      (blockEntry n r D.Q i k)
    simp only [zpow_zero, Units.val_one, one_mul, zero_add] at h0
    rw [h0, ← mul_assoc]
  have hp2 : pi0 p r hr (blockEntry n r abarB i k * blockEntry n r (cbarInv * D.Q * cbar) k j) =
      algebraMap (ZMod p) (GaloisField p r) (pascalSubOne (ZMod p) (n + 1) i k) *
        ((lam ^ (2 * ((k : ℤ) - j)) : (GaloisField p r)ˣ) : GaloisField p r) *
        pi0 p r hr (blockEntry n r D.Q k j) := by
    rw [blockEntry_blockKron, smul_one_mul, hqc_blk k j, map_smul, Algebra.smul_def,
      pi0_fieldMulMatrixGL_zpow_mul, ← mul_assoc,
      show (-((n : ℤ) - 2 * (k.1 : ℤ)) + ((n : ℤ) - 2 * (j.1 : ℤ))) = 2 * ((k : ℤ) - j) by ring]
  have hp3 : pi0 p r hr (blockEntry n r (cbarInv * abarB * cbar) i k * blockEntry n r D.Q k j) =
      algebraMap (ZMod p) (GaloisField p r) (pascalSubOne (ZMod p) (n + 1) i k) *
        ((lam ^ (2 * ((i : ℤ) - k)) : (GaloisField p r)ˣ) : GaloisField p r) *
        pi0 p r hr (blockEntry n r D.Q k j) := by
    rw [hc_blk i k, one_mul, smul_mul_assoc, map_smul, Algebra.smul_def]
    have h0 := pi0_fieldMulMatrixGL_zpow_mul p r hr lam (2 * ((i : ℤ) - k)) 0
      (blockEntry n r D.Q k j)
    simp only [zpow_zero, Units.val_one, mul_one, add_zero] at h0
    rw [h0, ← mul_assoc]
  have hp4 : pi0 p r hr (blockEntry n r (cbarInv * D.Q * cbar) i k * blockEntry n r abarB k j) =
      algebraMap (ZMod p) (GaloisField p r) (pascalSubOne (ZMod p) (n + 1) k j) *
        ((lam ^ (2 * ((i : ℤ) - k)) : (GaloisField p r)ˣ) : GaloisField p r) *
        pi0 p r hr (blockEntry n r D.Q i k) := by
    rw [blockEntry_blockKron, mul_smul_one, hqc_blk i k, map_smul, Algebra.smul_def,
      pi0_fieldMulMatrixGL_zpow_mul, ← mul_assoc,
      show (-((n : ℤ) - 2 * (i.1 : ℤ)) + ((n : ℤ) - 2 * (k.1 : ℤ))) = 2 * ((i : ℤ) - k) by ring]
  rw [hp1, hp2, hp3, hp4]

end BorelLiftExtraction

end Papers.arxiv_2411_16379
