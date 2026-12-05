module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v1),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.DModules.Holonomic.FiniteLength
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Multiplicity
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import Mathlib.Basic.Complex.Basic

/-!
# Coordinate-Subspace D-Module $\mathcal{B}_{Y|X}$ and Auxiliary Modules $\mathcal{M}'_l$ ($n=3$)

Formalization of the coordinate-subspace module $\mathcal{B}_{Y|X}$, its partial Fourier
equivalence, and the auxiliary simple holonomic modules $\mathcal{M}'_l$ from Section 3.1 of
Hiroyuki Ochiai, *A D-module approach to invariant distributions with finitely many orbits*
(`arXiv:2402.17340v1`), under standard Lean axioms:

- On $X = \mathbb{C}^6$ with $\mathcal{D} = W_{\mathrm{Fin}\,6}(\mathbb{C})$ and
  $Y = \{z_3 = z_6 = 0\}$, the simple holonomic left $\mathcal{D}$-module $\mathcal{B}_{Y|X}$,
  its canonical generator $\delta(z_3, z_6)$, and the partial Fourier automorphism
  `partialFourier36` on $(z_3, z_6)$.
- The auxiliary left ideals $\mathcal{I}'_l \subset W_{\mathrm{Fin}\,6}(\mathbb{C})$ and quotient
  modules $\mathcal{M}'_l = \mathcal{D}/\mathcal{I}'_l$, including $\mathcal{M}'_0 = 0$ and
  simplicity and holonomicity of $\mathcal{M}'_l$ for all $l \ge 1$.

## Main declarations

- `Papers.arxiv_2402_17340.partialFourier36`.
- `Papers.arxiv_2402_17340.idealJYXN3`, `Papers.arxiv_2402_17340.moduleBYXN3`,
  `Papers.arxiv_2402_17340.delta36`, `Papers.arxiv_2402_17340.moduleBYXN3SemilinearEquiv`,
  `Papers.arxiv_2402_17340.instIsSimpleModuleBYXN3`,
  `Papers.arxiv_2402_17340.isHolonomic_moduleBYXN3`.
- `Papers.arxiv_2402_17340.idealIPrimeN3`, `Papers.arxiv_2402_17340.moduleMPrimeN3`,
  `Papers.arxiv_2402_17340.idealIPrimeN3_zero_eq_top`,
  `Papers.arxiv_2402_17340.instSubsingletonModuleMPrimeN3Zero`,
  `Papers.arxiv_2402_17340.instIsSimpleModuleMPrimeN3Succ`,
  `Papers.arxiv_2402_17340.isSimpleModule_moduleMPrimeN3_of_pos`,
  `Papers.arxiv_2402_17340.isHolonomic_moduleMPrimeN3`,
  `Papers.arxiv_2402_17340.X1_notMem_idealIPrimeN3_succ`.

## Source correspondence

- `main.tex` (§3.1, lines 623–634 and 677–692).

## Formalization Notes

None (for $l = 0$, $z_3^0 = 1 \in \mathcal{I}'_0$ gives $\mathcal{M}'_0 = 0$ while
$\mathcal{M}'_l$ is simple and nonzero for $l \ge 1$).
-/

public section

namespace Papers.arxiv_2402_17340

open WeylAlgebra

private abbrev x6 (i : Fin 6) : WeylAlgebra ℂ (Fin 6) := X ℂ i
private abbrev d6 (i : Fin 6) : WeylAlgebra ℂ (Fin 6) := D ℂ i

/-! ### Partial Fourier automorphism on coordinates $z_3, z_6$ (`2, 5 : Fin 6`) -/

private def pfX36 (i : Fin 6) : WeylAlgebra ℂ (Fin 6) := if i = 2 ∨ i = 5 then d6 i else x6 i
private def pfD36 (i : Fin 6) : WeylAlgebra ℂ (Fin 6) := if i = 2 ∨ i = 5 then -x6 i else d6 i

private lemma isWeylPair_pf36 : IsWeylPair pfX36 pfD36 := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩ <;> dsimp [pfX36, pfD36]
  · split_ifs with hi hj hj
    · exact D_mul_D i j
    · exact D_mul_X_of_ne (by omega)
    · exact (D_mul_X_of_ne (by omega)).symm
    · exact X_mul_X i j
  · split_ifs with hi hj hj
    · simp [X_mul_X i j]
    · simp [(D_mul_X_of_ne (show j ≠ i by omega)).symm]
    · simp [D_mul_X_of_ne (show i ≠ j by omega)]
    · exact D_mul_D i j
  · split_ifs with hi hj hj
    · simp [(D_mul_X_of_ne hij.symm).symm]
    · simp [X_mul_X i j]
    · simp [D_mul_D i j]
    · exact D_mul_X_of_ne hij
  · split_ifs with hi
    · rw [neg_mul, mul_neg, D_mul_X_self, neg_add, neg_add_cancel_right]
    · exact D_mul_X_self i

private noncomputable def pfHom36 : WeylAlgebra ℂ (Fin 6) →ₐ[ℂ] WeylAlgebra ℂ (Fin 6) :=
  WeylAlgebra.lift ℂ ⟨(pfX36, pfD36), isWeylPair_pf36⟩

private noncomputable def pfInvHom36 : WeylAlgebra ℂ (Fin 6) →ₐ[ℂ] WeylAlgebra ℂ (Fin 6) :=
  (pfHom36.comp pfHom36).comp pfHom36

private lemma pfHom36_comp_inv : pfHom36.comp pfInvHom36 = AlgHom.id ℂ _ :=
  WeylAlgebra.algHom_ext
    (fun i ↦ by dsimp [pfInvHom36, pfHom36]; rw [lift_X]; dsimp [pfX36]; split_ifs with h <;>
      simp [pfX36, pfD36, h])
    (fun i ↦ by dsimp [pfInvHom36, pfHom36]; rw [lift_D]; dsimp [pfD36]; split_ifs with h <;>
      simp [pfX36, pfD36, h])

private lemma pfInvHom36_comp_hom : pfInvHom36.comp pfHom36 = AlgHom.id ℂ _ :=
  WeylAlgebra.algHom_ext
    (fun i ↦ by dsimp [pfInvHom36, pfHom36]; rw [lift_X]; dsimp [pfX36]; split_ifs with h <;>
      simp [pfX36, pfD36, h])
    (fun i ↦ by dsimp [pfInvHom36, pfHom36]; rw [lift_D]; dsimp [pfD36]; split_ifs with h <;>
      simp [pfX36, pfD36, h])

/-- Partial algebraic Fourier automorphism of `WeylAlgebra ℂ (Fin 6)` exchanging
$z_3 \mapsto \partial_3, \partial_3 \mapsto -z_3$ (`2 : Fin 6`) and
$z_6 \mapsto \partial_6, \partial_6 \mapsto -z_6$ (`5 : Fin 6`), while fixing the remaining four
coordinate-derivation pairs. -/
noncomputable def partialFourier36 : WeylAlgebra ℂ (Fin 6) ≃ₐ[ℂ] WeylAlgebra ℂ (Fin 6) :=
  AlgEquiv.ofAlgHom pfHom36 pfInvHom36 pfHom36_comp_inv pfInvHom36_comp_hom

@[simp, grind =]
theorem partialFourier36_X (i : Fin 6) :
    partialFourier36 (X ℂ i) = if i = 2 ∨ i = 5 then D ℂ i else X ℂ i := by
  change pfHom36 (X ℂ i) = _; simp [pfHom36, pfX36]

@[simp, grind =]
theorem partialFourier36_D (i : Fin 6) :
    partialFourier36 (D ℂ i) = if i = 2 ∨ i = 5 then -X ℂ i else D ℂ i := by
  change pfHom36 (D ℂ i) = _; simp [pfHom36, pfD36]

@[simp, grind =]
theorem partialFourier36_symm_X (i : Fin 6) :
    partialFourier36.symm (X ℂ i) = if i = 2 ∨ i = 5 then -D ℂ i else X ℂ i := by
  change pfInvHom36 (X ℂ i) = _; dsimp [pfInvHom36, pfHom36]; rw [lift_X]; dsimp [pfX36]
  split_ifs with h <;> simp [pfX36, pfD36, h]

@[simp, grind =]
theorem partialFourier36_symm_D (i : Fin 6) :
    partialFourier36.symm (D ℂ i) = if i = 2 ∨ i = 5 then X ℂ i else D ℂ i := by
  change pfInvHom36 (D ℂ i) = _; dsimp [pfInvHom36, pfHom36]; rw [lift_D]; dsimp [pfD36]
  split_ifs with h <;> simp [pfX36, pfD36, h]

/-! ### Twisted polynomial representation under `partialFourier36` and monomial annihilators -/

private def FourierPoly6 : Type := MvPolynomial (Fin 6) ℂ
private noncomputable instance instAddCommGroupFourierPoly6 : AddCommGroup FourierPoly6 :=
  inferInstanceAs (AddCommGroup (MvPolynomial (Fin 6) ℂ))
private noncomputable instance instModuleComplexFourierPoly6 : Module ℂ FourierPoly6 :=
  inferInstanceAs (Module ℂ (MvPolynomial (Fin 6) ℂ))
private noncomputable def toPoly6 : FourierPoly6 ≃ₗ[ℂ] MvPolynomial (Fin 6) ℂ :=
  LinearEquiv.refl ℂ (MvPolynomial (Fin 6) ℂ)
private instance instNontrivialFourierPoly6 : Nontrivial FourierPoly6 :=
  inferInstanceAs (Nontrivial (MvPolynomial (Fin 6) ℂ))
private noncomputable instance instSMulWeylFourierPoly6 :
    SMul (WeylAlgebra ℂ (Fin 6)) FourierPoly6 :=
  ⟨fun P f ↦ toPoly6.symm (partialFourier36 P • toPoly6 f)⟩
private lemma fourierPoly6_smul_def (P : WeylAlgebra ℂ (Fin 6)) (f : FourierPoly6) :
    toPoly6 (P • f) = partialFourier36 P • toPoly6 f := by rfl

private noncomputable instance instModuleWeylFourierPoly6 :
    Module (WeylAlgebra ℂ (Fin 6)) FourierPoly6 where
  one_smul f := toPoly6.injective (by simp [fourierPoly6_smul_def])
  mul_smul u v f := toPoly6.injective (by simp [fourierPoly6_smul_def, mul_smul])
  smul_zero u := toPoly6.injective (by simp [fourierPoly6_smul_def])
  smul_add u f g := toPoly6.injective (by simp [fourierPoly6_smul_def, smul_add])
  add_smul u v f := toPoly6.injective (by simp [fourierPoly6_smul_def, add_smul])
  zero_smul f := toPoly6.injective (by simp [fourierPoly6_smul_def])

private instance instIsScalarTowerFourierPoly6 :
    IsScalarTower ℂ (WeylAlgebra ℂ (Fin 6)) FourierPoly6 where
  smul_assoc r P f := toPoly6.injective (by
    change partialFourier36 (r • P) • toPoly6 f = r • (partialFourier36 P • toPoly6 f)
    rw [map_smul, smul_assoc])

private noncomputable instance instIsSimpleModuleFourierPoly6 :
    IsSimpleModule (WeylAlgebra ℂ (Fin 6)) FourierPoly6 := by
  rw [isSimpleModule_iff, isSimpleOrder_iff_isCoatom_bot]
  refine ⟨bot_ne_top, fun S hS ↦ ?_⟩
  let S' : Submodule (WeylAlgebra ℂ (Fin 6)) (MvPolynomial (Fin 6) ℂ) :=
    { carrier := {f | toPoly6.symm f ∈ S}
      add_mem' := fun {a b} ha hb ↦ by
        change toPoly6.symm (a + b) ∈ S; rw [map_add]; exact S.add_mem ha hb
      zero_mem' := by change toPoly6.symm 0 ∈ S; rw [map_zero]; exact S.zero_mem
      smul_mem' := fun P {f} (hf : toPoly6.symm f ∈ S) ↦ by
        change toPoly6.symm (P • f) ∈ S
        have hmem := S.smul_mem (partialFourier36.symm P) hf
        rwa [show partialFourier36.symm P • toPoly6.symm f = toPoly6.symm (P • f) from
          toPoly6.injective (by simp [fourierPoly6_smul_def])] at hmem }
  have hS'_ne : S' ≠ ⊥ := by
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hS)
    intro hb
    have hx' : toPoly6 x ∈ S' := by change toPoly6.symm (toPoly6 x) ∈ S; simpa using hxS
    rw [hb, Submodule.mem_bot] at hx'
    exact hx0 (toPoly6.injective (by simpa using hx'))
  have htop : S' = ⊤ := (eq_bot_or_eq_top S').resolve_left hS'_ne
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : toPoly6 x ∈ S' := htop ▸ Submodule.mem_top
  change toPoly6.symm (toPoly6 x) ∈ S at hx; simpa using hx

private theorem isHolonomic_fourierPoly6 :
    WeylAlgebra.IsHolonomic ℂ (Fin 6) FourierPoly6 := by
  let Γ₀ := MvPolynomial.restrictTotalDegree (Fin 6) ℂ
  let Γ : ℕ → Submodule ℂ FourierPoly6 := fun k ↦ (Γ₀ k).comap toPoly6.toLinearMap
  have hΓ₀ := isHolonomicFiltration_restrictTotalDegree ℂ (Fin 6)
  rw [isHolonomicFiltration_iff] at hΓ₀
  rcases hΓ₀ with ⟨hB₀, _, hfin₀, C, k₀, hbound₀⟩
  have equivΓ (k : ℕ) : Γ k ≃ₗ[ℂ] Γ₀ k :=
    LinearEquiv.ofBijective
      ((toPoly6.toLinearMap.comp (Γ k).subtype).codRestrict (Γ₀ k) fun z ↦ z.2)
      ⟨fun a b hab ↦ Subtype.ext (toPoly6.injective (congrArg Subtype.val hab)),
       fun y ↦ ⟨⟨toPoly6.symm y.1, by change toPoly6 (toPoly6.symm y.1) ∈ Γ₀ k; simp [y.2]⟩,
         Subtype.ext (by change toPoly6 (toPoly6.symm y.1) = y.1; simp)⟩⟩
  refine (isHolonomic_iff ℂ (Fin 6) FourierPoly6).mpr ⟨Γ, ?_⟩
  refine (isHolonomicFiltration_iff ℂ (Fin 6) Γ).mpr ⟨?_, ?_, ?_, C, k₀, ?_⟩
  · refine IsBernsteinFiltration.of_generators
      (fun a b hab x hx ↦ hB₀.mono hab hx) (fun i q x (hx : toPoly6 x ∈ Γ₀ q) ↦ ?_)
      (fun i q x (hx : toPoly6 x ∈ Γ₀ q) ↦ ?_)
    · change partialFourier36 (X ℂ i) • toPoly6 x ∈ Γ₀ (q + 1)
      rw [partialFourier36_X]; split_ifs
      · simpa [add_comm] using hB₀.smul_mem (D_mem_bernsteinFiltration_one i) hx
      · simpa [add_comm] using hB₀.smul_mem (X_mem_bernsteinFiltration_one i) hx
    · change partialFourier36 (D ℂ i) • toPoly6 x ∈ Γ₀ (q + 1)
      rw [partialFourier36_D]; split_ifs
      · rw [neg_smul]
        exact (Γ₀ (q + 1)).neg_mem
          (by simpa [add_comm] using hB₀.smul_mem (X_mem_bernsteinFiltration_one i) hx)
      · simpa [add_comm] using hB₀.smul_mem (D_mem_bernsteinFiltration_one i) hx
  · exact eq_top_iff.mpr fun x _ ↦ Submodule.mem_iSup_of_mem (toPoly6 x).totalDegree
      ((MvPolynomial.mem_restrictTotalDegree (Fin 6) _ (toPoly6 x)).mpr le_rfl)
  · intro k; have := hfin₀ k; exact Module.Finite.equiv (equivΓ k).symm
  · intro k hk; rw [(equivΓ k).finrank_eq]; exact hbound₀ k hk

private lemma c_smul_mem_leftIdeal {K : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6))}
    (c : ℂ) {w : WeylAlgebra ℂ (Fin 6)} (hw : w ∈ K) : c • w ∈ K := by
  rw [Algebra.smul_def, ← smul_eq_mul]; exact K.smul_mem _ hw

private def polyAnnIdeal (a b : ℕ) : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 6))
    {d6 0, d6 3, d6 4, d6 5, x6 1 * d6 1 - (a : ℂ) • 1, d6 1 ^ (a + 1),
     x6 2 * d6 2 - (b : ℂ) • 1, d6 2 ^ (b + 1)}

private lemma D_pow_mul_euler_self (i : Fin 6) (k : ℕ) :
    d6 i ^ k * (x6 i * d6 i) = x6 i * d6 i ^ (k + 1) + (k : ℂ) • d6 i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      d6 i ^ (k + 1) * (x6 i * d6 i)
        = d6 i * (x6 i * d6 i ^ (k + 1) + (k : ℂ) • d6 i ^ k) := by
            conv_lhs => rw [pow_succ', mul_assoc, ih]
      _ = (d6 i * x6 i) * d6 i ^ (k + 1) + (k : ℂ) • d6 i ^ (k + 1) := by
          rw [mul_add, mul_assoc, mul_smul_comm, ← pow_succ']
      _ = x6 i * d6 i ^ (k + 2) + ((k + 1 : ℕ) : ℂ) • d6 i ^ (k + 1) := by
          rw [D_mul_X_self, add_mul, one_mul, mul_assoc, ← pow_succ', Nat.cast_add, Nat.cast_one,
            add_smul, one_smul, add_assoc, add_comm (d6 i ^ (k + 1))]

private lemma D_pow_mul_mod_leftIdeal
    {K : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6))}
    (i : Fin 6) (a k : ℕ) (R : WeylAlgebra ℂ (Fin 6))
    (hcomm : Commute R (x6 i * d6 i - (a : ℂ) • 1)) (hcommD : Commute R (d6 i))
    (heul : x6 i * d6 i - (a : ℂ) • 1 ∈ K) (hpow : d6 i ^ (a + 1) ∈ K) :
    ∃ (c : ℂ) (d : ℕ), d6 i ^ k * R - (c • x6 i ^ d) * (d6 i ^ a * R) ∈ K := by
  have hstep : ∀ r : ℕ, ∃ (c : ℂ) (d : ℕ),
      d6 i ^ (a - r) * R - (c • x6 i ^ d) * (d6 i ^ a * R) ∈ K := fun r ↦ by
    induction r with
    | zero => exact ⟨1, 0, by simp⟩
    | succ r ih =>
      by_cases har : a ≤ r
      · rwa [show a - (r + 1) = a - r by omega]
      · push Not at har
        rcases ih with ⟨c₀, d₀, hp₀⟩
        set j := a - (r + 1)
        rw [show a - r = j + 1 by omega] at hp₀
        have heuler : (x6 i * d6 i ^ (j + 1) - ((a : ℂ) - (j : ℂ)) • d6 i ^ j) * R ∈ K := by
          have hm := K.smul_mem (d6 i ^ j * R) heul
          have hcalc : (d6 i ^ j * R) • (x6 i * d6 i - (a : ℂ) • 1) =
              (x6 i * d6 i ^ (j + 1) - ((a : ℂ) - (j : ℂ)) • d6 i ^ j) * R := by
            rw [smul_eq_mul, mul_assoc, hcomm.eq, ← mul_assoc, mul_sub, D_pow_mul_euler_self,
              mul_smul_comm, mul_one, sub_mul, add_mul, sub_smul, sub_mul, sub_mul,
              smul_mul_assoc, smul_mul_assoc]; abel
          rwa [hcalc] at hm
        have hne : (a : ℂ) - (j : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast (show a ≠ j by omega))
        set c := ((a : ℂ) - (j : ℂ))⁻¹
        refine ⟨c * c₀, d₀ + 1, ?_⟩
        have hlin : d6 i ^ j * R - ((c * c₀) • x6 i ^ (d₀ + 1)) * (d6 i ^ a * R) =
            -(c • ((x6 i * d6 i ^ (j + 1) - ((a : ℂ) - (j : ℂ)) • d6 i ^ j) * R)) +
            (c • x6 i) • (d6 i ^ (j + 1) * R - (c₀ • x6 i ^ d₀) * (d6 i ^ a * R)) := by
          rw [pow_succ', smul_eq_mul (a := c • x6 i), mul_sub, sub_mul,
            ← mul_assoc (c • x6 i) (c₀ • x6 i ^ d₀), smul_mul_smul_comm c,
            smul_mul_assoc c, ← mul_assoc (x6 i) (d6 i ^ (j + 1)) R,
            smul_mul_assoc ((a : ℂ) - (j : ℂ)), smul_sub, smul_smul c ((a : ℂ) - (j : ℂ)),
            inv_mul_cancel₀ hne, one_smul]; abel
        rw [hlin]
        exact K.add_mem (K.neg_mem (c_smul_mem_leftIdeal c heuler)) (K.smul_mem _ hp₀)
  by_cases hka : k ≤ a
  · obtain ⟨c, d, hp⟩ := hstep (a - k)
    exact ⟨c, d, (show a - (a - k) = k by omega) ▸ hp⟩
  · refine ⟨0, 0, ?_⟩
    simp only [zero_smul, zero_mul, sub_zero]
    rw [show k = (k - (a + 1)) + (a + 1) by omega, pow_add, mul_assoc,
      (hcommD.pow_right (a + 1)).symm.eq, ← mul_assoc]
    exact K.smul_mem (d6 i ^ (k - (a + 1)) * R) hpow

private lemma exists_mod_polyAnnIdeal (a b : ℕ) (P : WeylAlgebra ℂ (Fin 6)) :
    ∃ q : MvPolynomial (Fin 6) ℂ,
      P - ofMvPolynomialX ℂ (Fin 6) q * (d6 1 ^ a * d6 2 ^ b) ∈ polyAnnIdeal a b := by
  let S : Submodule ℂ (WeylAlgebra ℂ (Fin 6)) :=
    { carrier := {w | ∃ q : MvPolynomial (Fin 6) ℂ,
        w - ofMvPolynomialX ℂ (Fin 6) q * (d6 1 ^ a * d6 2 ^ b) ∈ polyAnnIdeal a b}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {u v} ⟨qu, hqu⟩ ⟨qv, hqv⟩ ↦ ⟨qu + qv, by
        have h := (polyAnnIdeal a b).add_mem hqu hqv
        rwa [← show (u + v) - ofMvPolynomialX ℂ (Fin 6) (qu + qv) * (d6 1 ^ a * d6 2 ^ b) =
          (u - ofMvPolynomialX ℂ (Fin 6) qu * (d6 1 ^ a * d6 2 ^ b)) +
          (v - ofMvPolynomialX ℂ (Fin 6) qv * (d6 1 ^ a * d6 2 ^ b)) by
            rw [map_add, add_mul]; abel] at h⟩
      smul_mem' := fun r {u} ⟨qu, hqu⟩ ↦ ⟨r • qu, by
        have h := c_smul_mem_leftIdeal r hqu
        rwa [smul_sub, ← smul_mul_assoc, ← map_smul] at h⟩ }
  suffices htop : S = ⊤ by have hP : P ∈ S := htop ▸ Submodule.mem_top; exact hP
  rw [eq_top_iff, ← (universalPbwBasis ℂ (Fin 6)).span_eq, Submodule.span_le]
  rintro w ⟨⟨α, β⟩, rfl⟩
  rw [universalPbwBasis_apply]
  have memGen {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, d6 3, d6 4, d6 5, x6 1 * d6 1 - (a : ℂ) • 1, d6 1 ^ (a + 1),
        x6 2 * d6 2 - (b : ℂ) • 1, d6 2 ^ (b + 1)} : Set _)) :
      g ∈ polyAnnIdeal a b := Submodule.subset_span hg
  by_cases h0345 : ∃ i ∈ ({0, 3, 4, 5} : Finset (Fin 6)), β i ≠ 0
  · rcases h0345 with ⟨i, hi, hβi⟩
    refine ⟨0, ?_⟩; simp only [map_zero, zero_mul, sub_zero]
    have hle : Finsupp.single i 1 ≤ β := fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [Finsupp.single_eq_same]; omega
      · simp [hji]
    rw [(tsub_add_cancel_of_le hle).symm, DMonomial_add, DMonomial_single_one, ← mul_assoc]
    refine (polyAnnIdeal a b).smul_mem _ (memGen ?_); fin_cases i <;> simp at hi ⊢
  · push Not at h0345
    have hβ : β = Finsupp.single 1 (β 1) + Finsupp.single 2 (β 2) := by
      ext j; fin_cases j <;> simp [h0345 0 (by decide), h0345 3 (by decide),
        h0345 4 (by decide), h0345 5 (by decide)]
    rw [hβ, DMonomial_add, DMonomial_single, DMonomial_single]
    obtain ⟨c₂, d₂, hp₂⟩ := D_pow_mul_mod_leftIdeal 2 b (β 2) 1 (Commute.one_left _)
      (Commute.one_left _) (memGen (by simp)) (memGen (by simp))
    simp only [mul_one] at hp₂
    have hcomm21 : Commute (d6 2 ^ b) (x6 1 * d6 1 - (a : ℂ) • 1) :=
      Commute.pow_left (Commute.sub_right
        (Commute.mul_right (commute_D_X_of_ne (by decide)) (commute_D 2 1))
        (by rw [Algebra.smul_def, mul_one]; exact (Algebra.commutes _ _).symm)) b
    obtain ⟨c₁, d₁, hp₁⟩ := D_pow_mul_mod_leftIdeal 1 a (β 1) (d6 2 ^ b) hcomm21
      ((commute_D 2 1).pow_left b) (memGen (by simp)) (memGen (by simp))
    have hcomm12 : d6 1 ^ β 1 * (c₂ • x6 2 ^ d₂) = (c₂ • x6 2 ^ d₂) * d6 1 ^ β 1 := by
      have hc : Commute (d6 1) (x6 2) := commute_D_X_of_ne (by decide)
      rw [mul_smul_comm, smul_mul_assoc, (Commute.pow_right (Commute.pow_left hc (β 1)) d₂).eq]
    have h1 := (polyAnnIdeal a b).smul_mem (d6 1 ^ β 1) hp₂
    rw [smul_eq_mul, mul_sub, ← mul_assoc (d6 1 ^ β 1), hcomm12, mul_assoc] at h1
    have h2 := (polyAnnIdeal a b).smul_mem (c₂ • x6 2 ^ d₂) hp₁
    rw [smul_eq_mul, mul_sub, ← mul_assoc (c₂ • x6 2 ^ d₂) (c₁ • x6 1 ^ d₁)] at h2
    have h12 := (polyAnnIdeal a b).add_mem h1 h2
    rw [sub_add_sub_cancel] at h12
    refine ⟨MvPolynomial.monomial α 1 * ((c₂ * c₁) • (MvPolynomial.X 2 ^ d₂ *
        MvPolynomial.X 1 ^ d₁)), ?_⟩
    have hm := (polyAnnIdeal a b).smul_mem (XMonomial ℂ α) h12
    have hX : ofMvPolynomialX ℂ (Fin 6) (MvPolynomial.monomial α 1) = XMonomial ℂ α := by
      simp [ofMvPolynomialX_monomial]
    have hpoly : ofMvPolynomialX ℂ (Fin 6)
        (MvPolynomial.monomial α 1 * ((c₂ * c₁) • (MvPolynomial.X 2 ^ d₂ *
          MvPolynomial.X 1 ^ d₁))) =
        XMonomial ℂ α * ((c₂ • x6 2 ^ d₂) * (c₁ • x6 1 ^ d₁)) := by
      rw [map_mul, hX, map_smul, map_mul, map_pow, map_pow,
        ofMvPolynomialX_X, ofMvPolynomialX_X, smul_mul_smul_comm]
    rw [hpoly]; simpa only [smul_eq_mul, mul_sub, mul_assoc] using hm

private lemma pderiv_X_pow_apply (i j : Fin 6) (n : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ^ n) =
      if j = i then (n : ℂ) • (MvPolynomial.X j) ^ (n - 1) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, Pi.single_eq_same, mul_one]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ (MvPolynomial.X j) n, smul_mul_assoc]; module
    · simp [hji]

private lemma D_pow_smul_X_pow_self (i : Fin 6) (n : ℕ) :
    d6 i ^ n • ((MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ^ n) =
      (n.factorial : ℂ) • (1 : MvPolynomial (Fin 6) ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, D_smul_mvPolynomial, pderiv_X_pow_apply]
    simp only [↓reduceIte, Nat.add_sub_cancel]
    rw [smul_comm (d6 i ^ n), ih, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma D_pow_smul_X_pow_mul_of_ne {i j : Fin 6} (hij : i ≠ j) (a b : ℕ) :
    d6 i ^ a • ((MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ^ a * MvPolynomial.X j ^ b) =
      (a.factorial : ℂ) • (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ^ b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_smul, D_smul_mvPolynomial, MvPolynomial.pderiv_mul,
      pderiv_X_pow_apply, pderiv_X_pow_apply]
    simp only [↓reduceIte, hij.symm, mul_zero, add_zero, Nat.add_sub_cancel, smul_mul_assoc]
    rw [smul_comm (d6 i ^ a), ih, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma ker_smul_X1_pow_X2_pow (a b : ℕ) (P : WeylAlgebra ℂ (Fin 6)) :
    P • ((MvPolynomial.X (1 : Fin 6) : MvPolynomial (Fin 6) ℂ) ^ a *
      MvPolynomial.X (2 : Fin 6) ^ b) = 0 ↔ P ∈ polyAnnIdeal a b := by
  set f : MvPolynomial (Fin 6) ℂ :=
    MvPolynomial.X (1 : Fin 6) ^ a * MvPolynomial.X (2 : Fin 6) ^ b
  have hDne {i : Fin 6} (h1 : i ≠ 1) (h2 : i ≠ 2) : d6 i • f = 0 := by
    dsimp [f]; rw [D_smul_mvPolynomial, MvPolynomial.pderiv_mul, pderiv_X_pow_apply,
      pderiv_X_pow_apply]; simp [h1.symm, h2.symm]
  have hle : polyAnnIdeal a b ≤ LinearMap.ker
      (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 6)) (MvPolynomial (Fin 6) ℂ) f) := by
    rw [polyAnnIdeal, Submodule.span_le]
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] <;>
      try (exact hDne (by decide) (by decide))
    · rw [sub_smul, mul_smul, smul_one_smul, D_smul_mvPolynomial, X_smul_mvPolynomial,
        MvPolynomial.pderiv_mul, pderiv_X_pow_apply, pderiv_X_pow_apply]
      simp only [↓reduceIte, (by decide : ¬(2 : Fin 6) = 1), mul_zero, add_zero]
      rcases a with _ | a
      · simp [f]
      · simp only [Nat.add_sub_cancel, smul_mul_assoc, mul_smul_comm]
        rw [show MvPolynomial.X (1 : Fin 6) * (MvPolynomial.X 1 ^ a * MvPolynomial.X 2 ^ b) = f by
          dsimp [f]; rw [pow_succ']; ring, sub_self]
    · rw [pow_succ', mul_smul, D_pow_smul_X_pow_mul_of_ne (by decide), smul_comm,
        D_smul_mvPolynomial, pderiv_X_pow_apply]; simp [(by decide : ¬(2 : Fin 6) = 1)]
    · rw [sub_smul, mul_smul, smul_one_smul, D_smul_mvPolynomial, X_smul_mvPolynomial,
        MvPolynomial.pderiv_mul, pderiv_X_pow_apply, pderiv_X_pow_apply]
      simp only [↓reduceIte, (by decide : ¬(1 : Fin 6) = 2), zero_mul, zero_add]
      rcases b with _ | b
      · simp [f]
      · simp only [Nat.add_sub_cancel, mul_smul_comm]
        rw [show MvPolynomial.X (2 : Fin 6) * (MvPolynomial.X 1 ^ a * MvPolynomial.X 2 ^ b) = f by
          dsimp [f]; rw [pow_succ']; ring, sub_self]
    · dsimp [f]
      rw [mul_comm (MvPolynomial.X 1 ^ a), pow_succ', mul_smul,
        D_pow_smul_X_pow_mul_of_ne (by decide), smul_comm, D_smul_mvPolynomial, pderiv_X_pow_apply]
      simp [(by decide : ¬(1 : Fin 6) = 2)]
  refine ⟨fun hPf ↦ ?_, fun hP ↦ hle hP⟩
  obtain ⟨q, hq⟩ := exists_mod_polyAnnIdeal a b P
  have h0 : (P - ofMvPolynomialX ℂ (Fin 6) q * (d6 1 ^ a * d6 2 ^ b)) • f = 0 := hle hq
  have hact : (d6 1 ^ a * d6 2 ^ b) • f =
      ((b.factorial : ℂ) * (a.factorial : ℂ)) • (1 : MvPolynomial (Fin 6) ℂ) := by
    dsimp [f]
    rw [mul_comm (MvPolynomial.X 1 ^ a), mul_smul, D_pow_smul_X_pow_mul_of_ne (by decide),
      smul_comm (d6 1 ^ a) (b.factorial : ℂ), D_pow_smul_X_pow_self, smul_smul]
  rw [sub_smul, hPf, zero_sub, neg_eq_zero, mul_smul, hact, ofMvPolynomialX_smul,
    mul_smul_comm, mul_one] at h0
  have hfac : (b.factorial : ℂ) * (a.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))
  simpa [(smul_eq_zero.mp h0).resolve_left hfac] using hq

private def preimageLeftIdeal (e : WeylAlgebra ℂ (Fin 6) ≃ₐ[ℂ] WeylAlgebra ℂ (Fin 6))
    (K : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6))) :
    Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)) where
  carrier := {P | e P ∈ K}
  zero_mem' := by change e 0 ∈ K; rw [map_zero]; exact K.zero_mem
  add_mem' ha hb := by change e (_ + _) ∈ K; rw [map_add]; exact K.add_mem ha hb
  smul_mem' A {P} hP := by change e (A * P) ∈ K; rw [map_mul]; exact K.smul_mem (e A) hP

/-! ### Simple holonomic system $\mathcal{B}_{Y|X}$ -/

/-- The defining left ideal
$\mathcal{J}_{Y|X} = \mathcal{D}\partial_1 + \mathcal{D}\partial_2 + \mathcal{D}z_3 +
\mathcal{D}\partial_4 + \mathcal{D}\partial_5 + \mathcal{D}z_6 \subset
W_{\mathrm{Fin}\,6}(\mathbb{C})$
associated with $Y = \{z_3 = z_6 = 0\} \subset \mathbb{C}^6$. -/
noncomputable def idealJYXN3 : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 6)) {D ℂ 0, D ℂ 1, X ℂ 2, D ℂ 3, D ℂ 4, X ℂ 5}

/-- Unfolding of `idealJYXN3`. -/
theorem idealJYXN3_def :
    idealJYXN3 =
      Submodule.span (WeylAlgebra ℂ (Fin 6)) {D ℂ 0, D ℂ 1, X ℂ 2, D ℂ 3, D ℂ 4, X ℂ 5} := by
  rfl

/-- The coordinate-subspace left $\mathcal{D}$-module
$\mathcal{B}_{Y|X} = W_{\mathrm{Fin}\,6}(\mathbb{C}) / \mathcal{J}_{Y|X}$ along
$Y = \{z_3 = z_6 = 0\} \subset \mathbb{C}^6$. -/
abbrev moduleBYXN3 : Type := WeylAlgebra ℂ (Fin 6) ⧸ idealJYXN3

/-- The canonical delta-section generator $\delta(z_3, z_6) = [1] \in \mathcal{B}_{Y|X}$. -/
noncomputable def delta36 : moduleBYXN3 := Submodule.Quotient.mk 1

/-- Unfolding of `delta36`. -/
theorem delta36_def : delta36 = Submodule.Quotient.mk 1 := by rfl

private lemma partialFourier36_mem_polyAnnIdeal_zero_iff (P : WeylAlgebra ℂ (Fin 6)) :
    partialFourier36 P ∈ polyAnnIdeal 0 0 ↔ P ∈ idealJYXN3 := by
  have memJ {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, d6 1, x6 2, d6 3, d6 4, x6 5} : Set _)) : g ∈ idealJYXN3 :=
    Submodule.subset_span hg
  have memP {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, d6 3, d6 4, d6 5, x6 1 * d6 1 - (0 : ℕ) • (1 : WeylAlgebra ℂ (Fin 6)),
        d6 1 ^ (0 + 1), x6 2 * d6 2 - (0 : ℕ) • (1 : WeylAlgebra ℂ (Fin 6)),
        d6 2 ^ (0 + 1)} : Set _)) : g ∈ polyAnnIdeal 0 0 := by
    rw [polyAnnIdeal]; simpa using Submodule.subset_span (by simpa using hg)
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have hsub : polyAnnIdeal 0 0 ≤ preimageLeftIdeal partialFourier36.symm idealJYXN3 := by
      rw [polyAnnIdeal, Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        change partialFourier36.symm _ ∈ idealJYXN3
      · simpa using memJ (by simp)
      · simpa using memJ (by simp)
      · simpa using memJ (by simp)
      · simpa using memJ (by simp)
      · simpa using idealJYXN3.smul_mem (x6 1) (memJ (by simp))
      · simpa using memJ (by simp)
      · simpa using idealJYXN3.neg_mem (idealJYXN3.smul_mem (d6 2) (memJ (by simp)))
      · simpa using memJ (by simp)
    simpa using (show partialFourier36.symm (partialFourier36 P) ∈ idealJYXN3 from hsub hP)
  · have hsub : idealJYXN3 ≤ preimageLeftIdeal partialFourier36 (polyAnnIdeal 0 0) := by
      rw [idealJYXN3, Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        change partialFourier36 _ ∈ polyAnnIdeal 0 0 <;> simpa using memP (by simp)
    exact hsub hP

private noncomputable def quotientEquivOfEval (f : FourierPoly6) (hf0 : f ≠ 0)
    (I : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)))
    (hker : ∀ P, P • f = 0 ↔ P ∈ I) :
    (WeylAlgebra ℂ (Fin 6) ⧸ I) ≃ₗ[WeylAlgebra ℂ (Fin 6)] FourierPoly6 := by
  let ev := LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 6)) FourierPoly6 f
  have hkerEq : I = LinearMap.ker ev := by ext P; exact (hker P).symm
  have hne : LinearMap.range ev ≠ ⊥ := fun hb ↦ by
    have h1 : f ∈ LinearMap.range ev := ⟨1, by simp [ev]⟩
    rw [hb, Submodule.mem_bot] at h1; exact hf0 h1
  have hsurj : Function.Surjective ev :=
    LinearMap.range_eq_top.mp ((eq_bot_or_eq_top (LinearMap.range ev)).resolve_left hne)
  exact (Submodule.quotEquivOfEq I _ hkerEq).trans (ev.quotKerEquivOfSurjective hsurj)

private noncomputable def moduleBYXN3EquivFourierPoly6 :
    moduleBYXN3 ≃ₗ[WeylAlgebra ℂ (Fin 6)] FourierPoly6 :=
  quotientEquivOfEval (toPoly6.symm 1)
    (fun h ↦ one_ne_zero (α := MvPolynomial (Fin 6) ℂ) (by simpa using congrArg toPoly6 h))
    idealJYXN3 fun P ↦ by
      rw [← toPoly6.map_eq_zero_iff, fourierPoly6_smul_def]
      simpa using (ker_smul_X1_pow_X2_pow 0 0 (partialFourier36 P)).trans
        (partialFourier36_mem_polyAnnIdeal_zero_iff P)

private lemma toPoly6_moduleBYXN3Equiv_mk (P : WeylAlgebra ℂ (Fin 6)) :
    toPoly6 (moduleBYXN3EquivFourierPoly6 (Submodule.Quotient.mk P)) =
      partialFourier36 P • (1 : MvPolynomial (Fin 6) ℂ) := by
  simp [moduleBYXN3EquivFourierPoly6, quotientEquivOfEval, fourierPoly6_smul_def]

local instance instRingHomInvPairPF36N3 :
    RingHomInvPair partialFourier36.toRingEquiv.toRingHom
      partialFourier36.symm.toRingEquiv.toRingHom :=
  ⟨RingHom.ext partialFourier36.symm_apply_apply,
    RingHom.ext partialFourier36.apply_symm_apply⟩

local instance instRingHomInvPairPF36SymmN3 :
    RingHomInvPair partialFourier36.symm.toRingEquiv.toRingHom
      partialFourier36.toRingEquiv.toRingHom :=
  ⟨RingHom.ext partialFourier36.apply_symm_apply,
    RingHom.ext partialFourier36.symm_apply_apply⟩

/-- Semilinear isomorphism $\mathcal{B}_{Y|X} \simeq \mathbb{C}[z_1, \dots, z_6]$ over
`partialFourier36.toRingHom` sending $\delta(z_3, z_6)$ to $1$. -/
noncomputable def moduleBYXN3SemilinearEquiv :
    moduleBYXN3 ≃ₛₗ[partialFourier36.toRingHom] MvPolynomial (Fin 6) ℂ where
  toFun x := toPoly6 (moduleBYXN3EquivFourierPoly6 x)
  invFun f := moduleBYXN3EquivFourierPoly6.symm (toPoly6.symm f)
  left_inv x := by simp
  right_inv f := by simp
  map_add' x y := by simp
  map_smul' P x := by rw [map_smul, fourierPoly6_smul_def]; rfl

@[simp]
theorem moduleBYXN3SemilinearEquiv_mk (P : WeylAlgebra ℂ (Fin 6)) :
    moduleBYXN3SemilinearEquiv (Submodule.Quotient.mk P) =
      partialFourier36 P • (1 : MvPolynomial (Fin 6) ℂ) :=
  toPoly6_moduleBYXN3Equiv_mk P

@[simp]
theorem moduleBYXN3SemilinearEquiv_delta36 :
    moduleBYXN3SemilinearEquiv delta36 = 1 := by
  rw [delta36_def, moduleBYXN3SemilinearEquiv_mk, map_one, one_smul]

/-- Injectivity of `moduleBYXN3SemilinearEquiv`. -/
theorem moduleBYXN3SemilinearEquiv_injective :
    Function.Injective moduleBYXN3SemilinearEquiv :=
  moduleBYXN3SemilinearEquiv.injective

/-- $\mathcal{B}_{Y|X}$ is a simple left $W_{\mathrm{Fin}\,6}(\mathbb{C})$-module. -/
noncomputable scoped instance instIsSimpleModuleBYXN3 :
    IsSimpleModule (WeylAlgebra ℂ (Fin 6)) moduleBYXN3 :=
  moduleBYXN3EquivFourierPoly6.isSimpleModule_iff.mpr inferInstance

/-- $\mathcal{B}_{Y|X}$ is a holonomic left $W_{\mathrm{Fin}\,6}(\mathbb{C})$-module. -/
theorem isHolonomic_moduleBYXN3 :
    WeylAlgebra.IsHolonomic ℂ (Fin 6) moduleBYXN3 :=
  isHolonomic_fourierPoly6.of_surjective moduleBYXN3EquivFourierPoly6.symm.surjective

/-! ### Auxiliary left ideals $\mathcal{I}'_l$ and simple holonomic quotients $\mathcal{M}'_l$ -/

/-- The auxiliary 8-generator left ideal
$\mathcal{I}'_l \subset W_{\mathrm{Fin}\,6}(\mathbb{C})$. -/
noncomputable def idealIPrimeN3 (l : ℕ) :
    Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 6))
    {D ℂ 0, D ℂ 3, D ℂ 4, X ℂ 5, X ℂ 1 * D ℂ 1 - (l : ℂ) • 1, D ℂ 1 ^ (l + 1),
     X ℂ 2 * D ℂ 2 + (l : ℂ) • 1, X ℂ 2 ^ l}

/-- Unfolding of `idealIPrimeN3`. -/
theorem idealIPrimeN3_def (l : ℕ) :
    idealIPrimeN3 l = Submodule.span (WeylAlgebra ℂ (Fin 6))
      {D ℂ 0, D ℂ 3, D ℂ 4, X ℂ 5, X ℂ 1 * D ℂ 1 - (l : ℂ) • 1, D ℂ 1 ^ (l + 1),
       X ℂ 2 * D ℂ 2 + (l : ℂ) • 1, X ℂ 2 ^ l} := by
  rfl

/-- The auxiliary quotient left $\mathcal{D}$-module
$\mathcal{M}'_l = W_{\mathrm{Fin}\,6}(\mathbb{C}) / \mathcal{I}'_l$. -/
abbrev moduleMPrimeN3 (l : ℕ) : Type := WeylAlgebra ℂ (Fin 6) ⧸ idealIPrimeN3 l

/-- At $l = 0$, $z_3^0 = 1 \in \mathcal{I}'_0$, so $\mathcal{I}'_0 = \top$. -/
@[simp]
theorem idealIPrimeN3_zero_eq_top : idealIPrimeN3 0 = ⊤ := by
  rw [eq_top_iff]; intro P _
  have h1 : x6 2 ^ 0 ∈ idealIPrimeN3 0 := by
    rw [idealIPrimeN3]; exact Submodule.subset_span (by simp)
  rw [pow_zero] at h1
  simpa using (idealIPrimeN3 0).smul_mem P h1

/-- At $l = 0$, $\mathcal{M}'_0$ is a subsingleton module. -/
scoped instance instSubsingletonModuleMPrimeN3Zero : Subsingleton (moduleMPrimeN3 0) :=
  Submodule.Quotient.subsingleton_iff.mpr idealIPrimeN3_zero_eq_top

private lemma partialFourier36_mem_polyAnnIdeal_succ_iff (m : ℕ) (P : WeylAlgebra ℂ (Fin 6)) :
    partialFourier36 P ∈ polyAnnIdeal (m + 1) m ↔ P ∈ idealIPrimeN3 (m + 1) := by
  have memI {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, d6 3, d6 4, x6 5, x6 1 * d6 1 - ((m + 1 : ℕ) : ℂ) • 1, d6 1 ^ (m + 2),
        x6 2 * d6 2 + ((m + 1 : ℕ) : ℂ) • 1, x6 2 ^ (m + 1)} : Set _)) :
      g ∈ idealIPrimeN3 (m + 1) := Submodule.subset_span hg
  have memP {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, d6 3, d6 4, d6 5, x6 1 * d6 1 - ((m + 1 : ℕ) : ℂ) • 1, d6 1 ^ (m + 2),
        x6 2 * d6 2 - (m : ℂ) • 1, d6 2 ^ (m + 1)} : Set _)) :
      g ∈ polyAnnIdeal (m + 1) m := Submodule.subset_span hg
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have hsub : polyAnnIdeal (m + 1) m ≤
        preimageLeftIdeal partialFourier36.symm (idealIPrimeN3 (m + 1)) := by
      rw [polyAnnIdeal, Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        change partialFourier36.symm _ ∈ idealIPrimeN3 (m + 1)
      · simpa using memI (by simp)
      · simpa using memI (by simp)
      · simpa using memI (by simp)
      · simpa using memI (by simp)
      · rw [show partialFourier36.symm (x6 1 * d6 1 - ((m + 1 : ℕ) : ℂ) • 1) =
          x6 1 * d6 1 - ((m + 1 : ℕ) : ℂ) • 1 by simp [map_sub, map_mul, map_smul, x6, d6]]
        exact memI (by simp)
      · simpa using memI (by simp)
      · rw [show partialFourier36.symm (x6 2 * d6 2 - (m : ℂ) • 1) =
            -(x6 2 * d6 2 + ((m + 1 : ℕ) : ℂ) • 1) by
          have hsx : partialFourier36.symm (x6 2) = -d6 2 := by simp [x6, d6]
          have hsd : partialFourier36.symm (d6 2) = x6 2 := by simp [x6, d6]
          rw [map_sub, map_mul, map_smul, map_one, hsx, hsd, neg_mul, D_mul_X_self,
            Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel]
        exact (idealIPrimeN3 (m + 1)).neg_mem (memI (by simp))
      · simpa using memI (by simp)
    simpa using
      (show partialFourier36.symm (partialFourier36 P) ∈ idealIPrimeN3 (m + 1) from hsub hP)
  · have hsub : idealIPrimeN3 (m + 1) ≤
        preimageLeftIdeal partialFourier36 (polyAnnIdeal (m + 1) m) := by
      rw [idealIPrimeN3, Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        change partialFourier36 _ ∈ polyAnnIdeal (m + 1) m
      · simpa using memP (by simp)
      · simpa using memP (by simp)
      · simpa using memP (by simp)
      · simpa using memP (by simp)
      · rw [show partialFourier36 (x6 1 * d6 1 - ((m + 1 : ℕ) : ℂ) • 1) =
          x6 1 * d6 1 - ((m + 1 : ℕ) : ℂ) • 1 by simp [map_sub, map_mul, map_smul, x6, d6]]
        exact memP (by simp)
      · simpa using memP (by simp)
      · rw [show partialFourier36 (x6 2 * d6 2 + ((m + 1 : ℕ) : ℂ) • 1) =
            -(x6 2 * d6 2 - (m : ℂ) • 1) by
          have hpx : partialFourier36 (x6 2) = d6 2 := by simp [x6, d6]
          have hpd : partialFourier36 (d6 2) = -x6 2 := by simp [x6, d6]
          rw [map_add, map_mul, map_smul, map_one, hpx, hpd, mul_neg, D_mul_X_self,
            Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel]
        exact (polyAnnIdeal (m + 1) m).neg_mem (memP (by simp))
      · simpa using memP (by simp)
    exact hsub hP

private noncomputable def moduleMPrimeN3SuccEquivFourierPoly6 (m : ℕ) :
    moduleMPrimeN3 (m + 1) ≃ₗ[WeylAlgebra ℂ (Fin 6)] FourierPoly6 :=
  quotientEquivOfEval
    (toPoly6.symm (MvPolynomial.X (1 : Fin 6) ^ (m + 1) * MvPolynomial.X (2 : Fin 6) ^ m))
    (fun h ↦ by
      have hev := congrArg (MvPolynomial.eval (fun _ : Fin 6 ↦ (1 : ℂ))) (congrArg toPoly6 h)
      simp at hev)
    (idealIPrimeN3 (m + 1)) fun P ↦ by
      rw [← toPoly6.map_eq_zero_iff, fourierPoly6_smul_def]
      simpa using (ker_smul_X1_pow_X2_pow (m + 1) m (partialFourier36 P)).trans
        (partialFourier36_mem_polyAnnIdeal_succ_iff m P)

/-- For every $m \in \mathbb{N}$, $\mathcal{M}'_{m+1} = \mathcal{D}/\mathcal{I}'_{m+1}$ is a
simple left $W_{\mathrm{Fin}\,6}(\mathbb{C})$-module. -/
noncomputable scoped instance instIsSimpleModuleMPrimeN3Succ (m : ℕ) :
    IsSimpleModule (WeylAlgebra ℂ (Fin 6)) (moduleMPrimeN3 (m + 1)) :=
  (moduleMPrimeN3SuccEquivFourierPoly6 m).isSimpleModule_iff.mpr inferInstance

/-- For $l > 0$, $\mathcal{M}'_l$ is a simple left $W_{\mathrm{Fin}\,6}(\mathbb{C})$-module. -/
theorem isSimpleModule_moduleMPrimeN3_of_pos {l : ℕ} (hl : 0 < l) :
    IsSimpleModule (WeylAlgebra ℂ (Fin 6)) (moduleMPrimeN3 l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl; infer_instance

/-- For every $l \in \mathbb{N}$, $\mathcal{M}'_l$ is a holonomic left
$W_{\mathrm{Fin}\,6}(\mathbb{C})$-module. -/
theorem isHolonomic_moduleMPrimeN3 (l : ℕ) :
    WeylAlgebra.IsHolonomic ℂ (Fin 6) (moduleMPrimeN3 l) := by
  rcases l with _ | m
  · exact isHolonomic_fourierPoly6.of_surjective (π := 0) (fun x ↦ ⟨0, Subsingleton.elim _ x⟩)
  · exact isHolonomic_fourierPoly6.of_surjective
      (moduleMPrimeN3SuccEquivFourierPoly6 m).symm.surjective

/-- The coordinate generator $z_2$ does not belong to $\mathcal{I}'_{m+1}$ ($m \in \mathbb{N}$). -/
theorem X1_notMem_idealIPrimeN3_succ (m : ℕ) :
    X ℂ (1 : Fin 6) ∉ idealIPrimeN3 (m + 1) := by
  intro hX
  have hp := (partialFourier36_mem_polyAnnIdeal_succ_iff m (x6 1)).mpr hX
  have h0 := (ker_smul_X1_pow_X2_pow (m + 1) m (partialFourier36 (x6 1))).mpr hp
  have hx1 : partialFourier36 (x6 1) = x6 1 := by simp [x6]
  rw [hx1, X_smul_mvPolynomial] at h0
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 6 ↦ (1 : ℂ))) h0; simp at hev

end Papers.arxiv_2402_17340
