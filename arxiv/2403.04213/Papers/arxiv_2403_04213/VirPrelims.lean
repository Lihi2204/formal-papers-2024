module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v2), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Papers.arxiv_2403_04213.LieAlgebras

/-!
# Rank-One Virasoro Modules: Definition and Polynomial Operator Calculus

Formalization of the rank-one Virasoro module $\Omega_{\mathrm{Vir}}(\lambda, \alpha)$ and
operator-level polynomial calculus from Section 2 of Chunguang Xia, Tianyu Ma, Xiao Dong, and
Mingjing Zhang, *Representations of non-finitely graded Lie algebras related to Virasoro algebra*
(`arXiv:2403.04213v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».shiftLinear`: polynomial shift $f(t) \mapsto f(t - c)$, reusing
  `LieAlgebra.Witt.shiftLinear`.
- `Papers.«arxiv-2403.04213».virGenEnd`: operator $f(t) \mapsto \lambda^i(t - i\alpha)f(t - i)$,
  reusing `LieAlgebra.Witt.dGenEnd`.
- `Papers.«arxiv-2403.04213».OmegaVir`: the free $\mathcal{U}(\mathfrak{h}_{\mathrm{Vir}})$-module
  of rank one $\Omega_{\mathrm{Vir}}(\lambda, \alpha) = \mathbb{C}[t]$ over $\mathrm{Vir}$
  (`LieAlgebra.Witt.OmegaModule ℂ`).
- `Papers.«arxiv-2403.04213».sequence_problem`: Lemma 2.2 (`\label{Sequence-problem}`),
  recurrence lemma showing $\beta_m = \beta_1^m$.

## Source correspondence

- `main.tex`: Section 2 (`L181–L257`), `\eqref{def-vir-mod}`,
  `\eqref{def-vir-mod-simple}`, `\label{Sequence-problem}`.
-/

public section

namespace Papers.arxiv_2403_04213

open Module

/-! ### Polynomial shifting and Virasoro differential-difference operators -/

/-- Shifting a polynomial `f(t)` to `f(t - c)` via composition with `X - C c`. -/
public noncomputable abbrev shiftLinear (c : ℂ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  LieAlgebra.Witt.shiftLinear c

/-- Evaluating `shiftLinear c` on a polynomial. -/
lemma shiftLinear_apply (c : ℂ) (f : Polynomial ℂ) :
    shiftLinear c f = f.comp (Polynomial.X - Polynomial.C c) := rfl

/-- Evaluating `shiftLinear c` on `X ^ k`. -/
lemma shiftLinear_X_pow (c : ℂ) (k : ℕ) :
    shiftLinear c (Polynomial.X ^ k) = (Polynomial.X - Polynomial.C c) ^ k := by
  simp

/-- Shifting commutes with polynomial multiplication. -/
lemma shiftLinear_mul (c : ℂ) (f g : Polynomial ℂ) :
    shiftLinear c (f * g) = shiftLinear c f * shiftLinear c g := by
  simp [Polynomial.mul_comp]

/-- Shifting by `a` then `b` equals shifting by `a + b`. -/
lemma shiftLinear_shiftLinear (a b : ℂ) (f : Polynomial ℂ) :
    shiftLinear a (shiftLinear b f) = shiftLinear (a + b) f :=
  LieAlgebra.Witt.shiftLinear_shiftLinear a b f

/-- The operator $f(t) \mapsto \lambda^i (t - i\alpha) f(t - i)$ on `Polynomial ℂ`. -/
@[expose] noncomputable def virGenEnd (lam α : ℂ) (i : ℤ) : Module.End ℂ (Polynomial ℂ) :=
  LieAlgebra.Witt.dGenEnd lam α i

/-- Formula for `virGenEnd` on any polynomial. -/
@[simp]
lemma virGenEnd_apply (lam α : ℂ) (i : ℤ) (f : Polynomial ℂ) :
    virGenEnd lam α i f =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        f.comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  simp only [virGenEnd, LieAlgebra.Witt.dGenEnd_apply, LieAlgebra.Witt.shiftLinear_apply,
    Polynomial.smul_eq_C_mul]
  ring

/-- Formula for `virGenEnd` on monomials $t^k$. -/
lemma virGenEnd_X_pow (lam α : ℂ) (i : ℤ) (k : ℕ) :
    virGenEnd lam α i (Polynomial.X ^ k) =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ k := by
  rw [virGenEnd_apply, Polynomial.X_pow_comp]

/-- Commutation relation `[virGenEnd i, virGenEnd j] = (j - i) virGenEnd (i + j)`
for `lam ≠ 0`. -/
lemma virGenEnd_bracket (lam α : ℂ) (hlam : lam ≠ 0) (i j : ℤ) :
    virGenEnd lam α i ∘ₗ virGenEnd lam α j - virGenEnd lam α j ∘ₗ virGenEnd lam α i =
      ((j - i : ℤ) : ℂ) • virGenEnd lam α (i + j) :=
  LieAlgebra.Witt.dGenEnd_bracket hlam α i j

/-! ### Generic `Vir`-module constructor from basis operators -/

/-- Equip a `ℂ`-vector space `M` with a map `Vir →ₗ[ℂ] Module.End ℂ M` from basis operators
`T : ℤ → Module.End ℂ M`. -/
@[expose] noncomputable def virModuleMap (M : Type*) [AddCommGroup M] [Module ℂ M]
    (T : ℤ → Module.End ℂ M) : Vir →ₗ[ℂ] Module.End ℂ M :=
  LieAlgebra.Witt.wittModuleMap M (fun i ↦ -T i)

/-- Evaluating `virModuleMap` on `Vir.gen i`. -/
@[simp]
lemma virModuleMap_gen (M : Type*) [AddCommGroup M] [Module ℂ M]
    (T : ℤ → Module.End ℂ M) (i : ℤ) :
    virModuleMap M T (Vir.gen i) = T i := by
  rw [virModuleMap, Vir.gen_def, map_neg, LieAlgebra.Witt.wittModuleMap_L, neg_neg]

/-- Commutator identity for `virModuleMap` on arbitrary `Vir` elements. -/
lemma virModuleMap_lie (M : Type*) [AddCommGroup M] [Module ℂ M]
    (T : ℤ → Module.End ℂ M)
    (hT : ∀ i j : ℤ, T i ∘ₗ T j - T j ∘ₗ T i = ((j - i : ℤ) : ℂ) • T (i + j))
    (x y : Vir) (m : M) :
    virModuleMap M T ⁅x, y⁆ m =
      virModuleMap M T x (virModuleMap M T y m) -
        virModuleMap M T y (virModuleMap M T x m) := by
  have hS : ∀ i j : ℤ,
      (-T i) ∘ₗ (-T j) - (-T j) ∘ₗ (-T i) = ((i - j : ℤ) : ℂ) • (-T (i + j)) := by
    intro i j
    have hij : ((j - i : ℤ) : ℂ) = -((i - j : ℤ) : ℂ) := by push_cast; ring
    rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, LinearMap.comp_neg,
      LinearMap.neg_comp, neg_neg, hT i j, hij, neg_smul, smul_neg]
  have hlie := LieAlgebra.Witt.wittModuleMap_lie M (fun i ↦ -T i) hS x y
  simpa [virModuleMap] using LinearMap.congr_fun hlie m

/-! ### API for the polynomial Virasoro module `OmegaVir` -/

namespace OmegaVir

section Linear

variable {lam α : ℂ} {hlam : lam ≠ 0}

/-- Extensionality for `OmegaVir lam α hlam`. -/
lemma ext {u v : OmegaVir lam α hlam} (h : u.toPoly = v.toPoly) : u = v :=
  LieAlgebra.Witt.OmegaModule.ext h

/-- Equivalence between `Polynomial ℂ` and `OmegaVir lam α hlam`. -/
@[expose] def ofPoly (f : Polynomial ℂ) : OmegaVir lam α hlam := ⟨f⟩

/-- `toPoly` of `ofPoly`. -/
@[simp] lemma toPoly_ofPoly (f : Polynomial ℂ) :
    (ofPoly (lam := lam) (α := α) (hlam := hlam) f).toPoly = f := rfl

/-- `ofPoly` of `toPoly`. -/
@[simp] lemma ofPoly_toPoly (v : OmegaVir lam α hlam) : ofPoly v.toPoly = v := rfl

/-- Underlying polynomial of `0`. -/
lemma toPoly_zero : (0 : OmegaVir lam α hlam).toPoly = 0 := rfl

/-- `toPoly` preserves addition. -/
lemma toPoly_add (u v : OmegaVir lam α hlam) :
    (u + v).toPoly = u.toPoly + v.toPoly := rfl

/-- `toPoly` preserves negation. -/
lemma toPoly_neg (u : OmegaVir lam α hlam) : (-u).toPoly = -u.toPoly := rfl

/-- `toPoly` preserves subtraction. -/
lemma toPoly_sub (u v : OmegaVir lam α hlam) :
    (u - v).toPoly = u.toPoly - v.toPoly := rfl

/-- `toPoly` preserves `ℕ`-scalar multiplication. -/
lemma toPoly_nsmul (n : ℕ) (u : OmegaVir lam α hlam) :
    (n • u).toPoly = n • u.toPoly := rfl

/-- `toPoly` preserves `ℤ`-scalar multiplication. -/
lemma toPoly_zsmul (n : ℤ) (u : OmegaVir lam α hlam) :
    (n • u).toPoly = n • u.toPoly := rfl

/-- `toPoly` preserves `ℂ`-scalar multiplication. -/
lemma toPoly_smul (c : ℂ) (u : OmegaVir lam α hlam) :
    (c • u).toPoly = c • u.toPoly := rfl

/-- Linear equivalence `OmegaVir lam α hlam ≃ₗ[ℂ] Polynomial ℂ`. -/
@[expose] noncomputable def toPolyLinearEquiv : OmegaVir lam α hlam ≃ₗ[ℂ] Polynomial ℂ :=
  LieAlgebra.Witt.OmegaModule.toPolyLinearEquiv ℂ lam α hlam

/-- Evaluating `toPolyLinearEquiv`. -/
@[simp] lemma toPolyLinearEquiv_apply (v : OmegaVir lam α hlam) :
    toPolyLinearEquiv v = v.toPoly := rfl

/-- Evaluating `toPolyLinearEquiv.symm`. -/
@[simp] lemma toPolyLinearEquiv_symm_apply (f : Polynomial ℂ) :
    (toPolyLinearEquiv (lam := lam) (α := α) (hlam := hlam)).symm f = ofPoly f := rfl

/-- `toPoly` preserves finite sums. -/
@[simp] lemma toPoly_sum {ι : Type*} (s : Finset ι) (f : ι → OmegaVir lam α hlam) :
    (∑ x ∈ s, f x).toPoly = ∑ x ∈ s, (f x).toPoly :=
  map_sum (toPolyLinearEquiv (lam := lam) (α := α) (hlam := hlam)) f s

/-- `toPoly` of the `Vir`-action on `OmegaVir`. -/
lemma toPoly_bracket (x : Vir) (v : OmegaVir lam α hlam) :
    (⁅x, v⁆).toPoly = virModuleMap (Polynomial ℂ) (virGenEnd lam α) x v.toPoly :=
  LieAlgebra.Witt.OmegaModule.toPoly_bracket x v

/-- Explicit action of `Vir.gen i` on `OmegaVir lam α hlam`:
$L_i \cdot f(t) = \lambda^i (t - i\alpha) f(t - i)$. -/
lemma toPoly_bracket_gen (i : ℤ) (v : OmegaVir lam α hlam) :
    (⁅Vir.gen i, v⁆).toPoly =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        v.toPoly.comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  rw [toPoly_bracket, virModuleMap_gen, virGenEnd_apply]

/-- Explicit action of `Vir.gen i` on monomials $t^k$. -/
lemma toPoly_bracket_gen_X_pow (i : ℤ) (k : ℕ) :
    (⁅Vir.gen i, (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam)⁆).toPoly =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ k := by
  rw [toPoly_bracket_gen, Polynomial.X_pow_comp]

/-- `OmegaVir lam α hlam` is a free $\mathcal{U}(\mathfrak{h}_{\mathrm{Vir}})$-module of
rank one. -/
theorem isFreeRankOne :
    IsFreeRankOne Vir Vir.cartanVir (OmegaVir lam α hlam) := by
  rw [isFreeRankOne_iff]
  exact ⟨LieAlgebra.Witt.OmegaModule.isFree_cartanSubalgebra ℂ lam α hlam,
    LieAlgebra.Witt.OmegaModule.rank_cartanSubalgebra ℂ lam α hlam⟩

/-- At `α = 0`, the canonical proper nonzero `Vir`-submodule `t Ω_Vir(λ, 0) = {v | X ∣ v.toPoly}`,
reusing `LieAlgebra.Witt.OmegaModule.tSubmodule`. -/
public noncomputable abbrev tSubmodule (lam : ℂ) (hlam : lam ≠ 0) :
    LieSubmodule ℂ Vir (OmegaVir lam 0 hlam) :=
  LieAlgebra.Witt.OmegaModule.tSubmodule lam hlam

/-- Membership in `OmegaVir.tSubmodule lam hlam` means `Polynomial.X ∣ v.toPoly`. -/
lemma mem_tSubmodule_iff {v : OmegaVir lam 0 hlam} :
    v ∈ tSubmodule lam hlam ↔ Polynomial.X ∣ v.toPoly :=
  LieAlgebra.Witt.OmegaModule.mem_tSubmodule_iff lam hlam

/-- `OmegaVir.tSubmodule lam hlam` is nonzero. -/
lemma tSubmodule_ne_bot (lam : ℂ) (hlam : lam ≠ 0) : tSubmodule lam hlam ≠ ⊥ :=
  LieAlgebra.Witt.OmegaModule.tSubmodule_ne_bot lam hlam

/-- `OmegaVir.tSubmodule lam hlam` is proper. -/
lemma tSubmodule_ne_top (lam : ℂ) (hlam : lam ≠ 0) : tSubmodule lam hlam ≠ ⊤ :=
  LieAlgebra.Witt.OmegaModule.tSubmodule_ne_top lam hlam

end Linear

end OmegaVir

/-! ### Subleading polynomial shift identity and `Sequence-problem` -/

/-- Coefficient of degree `d - 1` in `p.comp (X - C c)` when `p.natDegree ≤ d`. -/
lemma coeff_sub_one_comp_X_sub (p : Polynomial ℂ) (c : ℂ) (d : ℕ)
    (hd : p.natDegree ≤ d) :
    (p.comp (Polynomial.X - Polynomial.C c)).coeff (d - 1) =
      if d = 0 then p.coeff 0 else p.coeff (d - 1) - (d : ℂ) * c * p.coeff d := by
  split_ifs with hd0
  · subst hd0
    have hp0 : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hd
    conv_lhs => rw [hp0, Polynomial.C_comp]
    rw [Polynomial.coeff_C_zero]
  · by_cases hdeg : p.natDegree = d
    · subst hdeg
      have h := LieAlgebra.Witt.coeff_sub_one_comp_X_sub c p (by omega)
      rw [Polynomial.leadingCoeff] at h
      exact h
    · have hp0 : p.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, mul_zero, sub_zero]
      by_cases hsub : p.natDegree = d - 1
      · by_cases h1 : d = 1
        · subst h1
          have hpC : p = Polynomial.C (p.coeff 0) :=
            Polynomial.eq_C_of_natDegree_le_zero (by omega)
          conv_lhs => rw [hpC, Polynomial.C_comp]
          rw [Polynomial.coeff_C_zero]
        · have hdeg_comp : (p.comp (Polynomial.X - Polynomial.C c)).natDegree = d - 1 := by
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, hsub]
          have hlead := Polynomial.leadingCoeff_comp (p := p)
            (q := Polynomial.X - Polynomial.C c)
            (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
          rw [Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one] at hlead
          rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg_comp, hsub] at hlead
          exact hlead
      · have hdeg_comp := Polynomial.natDegree_comp_le (p := p) (q := Polynomial.X - Polynomial.C c)
        rw [Polynomial.natDegree_X_sub_C, mul_one] at hdeg_comp
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- A complex sequence $(\beta_m)_{m \ge 0}$ satisfying $\beta_0 = 1$ and
$\beta_{m+n} + (n - m)\beta_{m+n+1} = \beta_n \beta_m + n \beta_m \beta_{n+1} -
m \beta_n \beta_{m+1}$ satisfies $\beta_m = \beta_1^m$ for all $m \in \mathbb{N}$. -/
theorem sequence_problem (β : ℕ → ℂ) (h0 : β 0 = 1)
    (hrec : ∀ m n : ℕ,
      β (m + n) + ((n : ℂ) - m) * β (m + n + 1) =
        β n * β m + (n : ℂ) * β m * β (n + 1) - (m : ℂ) * β n * β (m + 1)) :
    ∀ m : ℕ, β m = (β 1) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa using h0
    | 1 => simp
    | 2 =>
      have h11 := hrec 1 1
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at h11
      rw [h11]
      ring
    | 3 =>
      have h12 := hrec 1 2
      have h21 := hrec 2 1
      have h2 : β 2 = β 1 ^ 2 := ih 2 (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at h12 h21
      have hsum : 2 * β 3 = 2 * β 1 ^ 3 := by
        calc
          2 * β 3
              = (β (1 + 2) + (2 - 1) * β (1 + 2 + 1)) +
                  (β (2 + 1) + (1 - 2) * β (2 + 1 + 1)) := by ring
          _ = (β 2 * β 1 + 2 * β 1 * β (2 + 1) - 1 * β 2 * β (1 + 1)) +
                (β 1 * β 2 + 1 * β 2 * β (1 + 1) - 2 * β 1 * β (2 + 1)) := by rw [h12, h21]
          _ = 2 * β 1 * β 2 := by ring
          _ = 2 * β 1 ^ 3 := by rw [h2]; ring
      calc
        β 3 = (2 * β 3) / 2 := by ring
        _ = (2 * β 1 ^ 3) / 2 := by rw [hsum]
        _ = β 1 ^ 3 := by ring
    | n + 4 =>
      have hk := hrec (n + 2) 1
      have hk1 : n + 2 + 1 = n + 3 := by omega
      have hk2 : n + 2 + 1 + 1 = n + 4 := by omega
      rw [hk1, hk2] at hk
      have ih2 : β (n + 2) = β 1 ^ (n + 2) := ih (n + 2) (by omega)
      have ih3 : β (n + 3) = β 1 ^ (n + 3) := ih (n + 3) (by omega)
      have ih_two : β 2 = β 1 ^ 2 := ih 2 (by omega)
      rw [ih2, ih3, ih_two] at hk
      have hne : -((n : ℂ) + 1) ≠ 0 := by
        intro h
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hre := congrArg Complex.re h
        simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
          Complex.zero_re] at hre
        linarith
      have hmul : -((n : ℂ) + 1) * β (n + 4) = -((n : ℂ) + 1) * β 1 ^ (n + 4) := by
        calc
          -((n : ℂ) + 1) * β (n + 4)
              = (β 1 ^ (n + 3) + (((1 : ℕ) : ℂ) - ((n + 2 : ℕ) : ℂ)) * β (n + 4)) -
                  β 1 ^ (n + 3) := by push_cast; ring
          _ = (β 1 * β 1 ^ (n + 2) + ((1 : ℕ) : ℂ) * β 1 ^ (n + 2) * β 1 ^ 2 -
                ((n + 2 : ℕ) : ℂ) * β 1 * β 1 ^ (n + 3)) - β 1 ^ (n + 3) := by rw [hk]
          _ = -((n : ℂ) + 1) * β 1 ^ (n + 4) := by push_cast; ring
      exact mul_left_cancel₀ hne hmul

end Papers.arxiv_2403_04213
