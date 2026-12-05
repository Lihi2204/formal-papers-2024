module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine subtraction law on semigroups", arXiv:2401.06147 (v1),
   https://arxiv.org/abs/2401.06147. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06147.Example

/-!
# Compiling Counterexamples for Source Discrepancies

Mechanically verified counterexamples on genuine carriers satisfying all standing and local
assumptions of Ahmed Jafar, Omar Ajebbar, and Elhoucien Elqorachi, *A Kannappan-sine subtraction
law on semigroups* (`arXiv:2401.06147v1`), corresponding to `README.md#formalization-notes`:

1. **Erratum 1 (`erratum_1_thm5_1_family7_A_zero_counterexample`)**: Theorem 5.1(7) and
   Theorem 6.1(8) (`kannappan_sine_sub.tex:390,606`) require $A \neq 0$ on $S \setminus I_\chi$,
   which excludes valid solutions with $\alpha = 0$, $A = 0$, and $\rho \neq 0$
   ($\Psi_{A\chi, \rho} \neq 0$) produced by the authors' own Subcase 2.1(ii)
   (`kannappan_sine_sub.tex:480-492`). Constructed on a 4-element commutative monoid
   `FourElemMonoid = {one, zeroA, zeroB, absZero}`.
2. **Erratum 2 (`erratum_2_thm6_1_family6_beta_vs_delta`)**: Theorem 6.1(6)
   (`kannappan_sine_sub.tex:595`) prints `2bβ` (with unbound `β`) instead of `2bδ`. Verified on
   `Multiplicative ℤ` with $\sigma(n) = -n$, $z_0 = 1$ (`Multiplicative.ofAdd 1`), $\lambda = 1$,
   $\chi(n) = 2^n$.
3. **Erratum 3 (`erratum_3_example_7_1_family4_diff_two`)**: Section 7 Example 7.1
   (`kannappan_sine_sub.tex:683`) claims that $s_0 \neq t_0$ forces $a_1 = a_2$ from
   $a_1^{s_0} a_2^{t_0} = a_2^{s_0} a_1^{t_0}$, eliminating family (4). On `ExampleSemigroup`
   with $z_0 = (1, 3)$ ($s_0 \neq t_0$, $|s_0 - t_0| = 2$), taking $(a_1, a_2) = (1, -1)$ gives a
   genuine solution in family (4) with $\chi \circ \sigma \neq \chi$.
-/

public section

namespace Papers.arxiv_2401_06147

open SemigroupFunctionalEquation

section Erratum1

/-- A 4-element commutative monoid `{one, zeroA, zeroB, absZero}` where `one` is the identity
and the product of any two non-identity elements is `absZero`. -/
inductive FourElemMonoid : Type
  | one
  | zeroA
  | zeroB
  | absZero
  deriving DecidableEq

/-- Multiplication on `FourElemMonoid`. -/
@[expose] def fourMul : FourElemMonoid → FourElemMonoid → FourElemMonoid
  | .one, x => x
  | x, .one => x
  | _, _ => .absZero

instance : Semigroup FourElemMonoid where
  mul := fourMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Involutive semigroup automorphism swapping `zeroA` and `zeroB` and fixing `one` and
`absZero`. -/
@[expose] def fourSigma : FourElemMonoid ≃* FourElemMonoid where
  toFun
    | .one => .one
    | .zeroA => .zeroB
    | .zeroB => .zeroA
    | .absZero => .absZero
  invFun
    | .one => .one
    | .zeroA => .zeroB
    | .zeroB => .zeroA
    | .absZero => .absZero
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_mul' x y := by cases x <;> cases y <;> rfl

theorem fourSigma_involutive : Function.Involutive fourSigma := by
  intro x
  cases x <;> rfl

/-- The exponential `χ` sending `one ↦ 1` and all other elements to `0`. -/
@[expose] def fourChi : FourElemMonoid →ₙ* ℂ where
  toFun
    | .one => 1
    | _ => 0
  map_mul' x y := by
    cases x <;> cases y
    · exact (mul_one (1 : ℂ)).symm
    · exact (one_mul (0 : ℂ)).symm
    · exact (one_mul (0 : ℂ)).symm
    · exact (one_mul (0 : ℂ)).symm
    · exact (mul_one (0 : ℂ)).symm
    · exact (zero_mul (0 : ℂ)).symm
    · exact (zero_mul (0 : ℂ)).symm
    · exact (zero_mul (0 : ℂ)).symm
    · exact (mul_one (0 : ℂ)).symm
    · exact (zero_mul (0 : ℂ)).symm
    · exact (zero_mul (0 : ℂ)).symm
    · exact (zero_mul (0 : ℂ)).symm
    · exact (mul_one (0 : ℂ)).symm
    · exact (zero_mul (0 : ℂ)).symm
    · exact (zero_mul (0 : ℂ)).symm
    · exact (zero_mul (0 : ℂ)).symm

/-- The zero additive map `A = 0` on `FourElemMonoid`. -/
@[expose] def fourA : FourElemMonoid → ℂ := fun _ ↦ 0

/-- The odd function `ρ` on `P_χ = {zeroA, zeroB}` with `ρ(zeroA) = 1`, `ρ(zeroB) = -1`. -/
@[expose] def fourRho : FourElemMonoid → ℂ
  | .zeroA => 1
  | .zeroB => -1
  | _ => 0

/-- **Erratum 1 Counterexample**: On `FourElemMonoid` with `σ = fourSigma` and `z₀ = .one`,
the pair `(f, g) = (ebanksPsi fourChi fourA fourRho, fourChi)` is linearly independent and solves
`IsKannappanSineSubEq fourSigma .one f g`, belonging to the sharp family `KannappanSineSubSol7`
with `α = 0, c = 0, δ = 1`, yet `A = fourA = 0` identically (violating the printed `A ≠ 0`
requirement in Theorem 5.1(7) and Theorem 6.1(8)). -/
theorem erratum_1_thm5_1_family7_A_zero_counterexample :
    ∃ (f g : FourElemMonoid → ℂ),
      IsKannappanSineSubEq fourSigma .one f g ∧
      LinearIndependent ℂ ![f, g] ∧
      KannappanSineSubSol7 fourSigma .one f g ∧
      ¬ ∃ (α c δ : ℂ) (χ : FourElemMonoid →ₙ* ℂ) (A ρ : FourElemMonoid → ℂ),
        δ ≠ 0 ∧ α * c + δ ≠ 0 ∧
        IsEbanksExtension χ A ρ ∧ (∃ x ∈ (nullSpace χ)ᶜ, A x ≠ 0) ∧
        (∀ x : FourElemMonoid, χ (fourSigma x) = χ x) ∧
        (∀ x ∈ (nullSpace χ)ᶜ, A (fourSigma x) = -A x) ∧
        (∀ x ∈ ebanksPrimeSet χ, ρ (fourSigma x) = -ρ x) ∧
        χ .one = 1 / (α * c + δ) ∧ A .one = -α / (α * c + δ) ∧
        (∀ x : FourElemMonoid, f x = (α * χ x + (α * c + δ) * ebanksPsi χ A ρ x) / δ) ∧
        (∀ x : FourElemMonoid, g x = (χ x + c * ebanksPsi χ A ρ x) / δ) := by
  have hχ_exp : IsExponential fourChi := by
    rw [isExponential_iff]
    refine ⟨.one, ?_⟩
    change (1 : ℂ) ≠ 0
    norm_num
  have hnull : nullSpace fourChi = {.zeroA, .zeroB, .absZero} := by
    ext x
    cases x <;> simp [mem_nullSpace_iff, fourChi]
  have hcompl : (nullSpace fourChi)ᶜ = {.one} := by
    ext x
    cases x <;> simp [fourChi]
  have hmulSq_eq : ∀ z : FourElemMonoid, z ∈ mulSq (nullSpace fourChi) → z = .absZero := by
    intro z hz
    rw [mem_mulSq_iff] at hz
    rcases hz with ⟨a, ha, b, hb, hab⟩
    cases a <;> cases b <;> simp [mem_nullSpace_iff, fourChi] at ha hb
    all_goals exact hab
  have hprime : ebanksPrimeSet fourChi = {.zeroA, .zeroB} := by
    ext x
    rw [mem_ebanksPrimeSet_iff]
    cases x
    · simp [fourChi]
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
      refine ⟨⟨by simp [mem_nullSpace_iff, fourChi], fun h ↦ by cases hmulSq_eq _ h⟩,
        fun y hy v hv ↦ ?_⟩
      rw [hcompl, Set.mem_singleton_iff] at hy hv
      subst hy hv
      have h1 : FourElemMonoid.one * .zeroA = .zeroA := rfl
      have h2 : FourElemMonoid.zeroA * .one = .zeroA := rfl
      rw [h1, h2]
      refine ⟨⟨by simp [mem_nullSpace_iff, fourChi], fun h ↦ by cases hmulSq_eq _ h⟩,
        ⟨by simp [mem_nullSpace_iff, fourChi], fun h ↦ by cases hmulSq_eq _ h⟩,
        ⟨by simp [mem_nullSpace_iff, fourChi], fun h ↦ by cases hmulSq_eq _ h⟩⟩
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
      refine ⟨⟨by simp [mem_nullSpace_iff, fourChi], fun h ↦ by cases hmulSq_eq _ h⟩,
        fun y hy v hv ↦ ?_⟩
      rw [hcompl, Set.mem_singleton_iff] at hy hv
      subst hy hv
      have h1 : FourElemMonoid.one * .zeroB = .zeroB := rfl
      have h2 : FourElemMonoid.zeroB * .one = .zeroB := rfl
      rw [h1, h2]
      refine ⟨⟨by simp [mem_nullSpace_iff, fourChi], fun h ↦ by cases hmulSq_eq _ h⟩,
        ⟨by simp [mem_nullSpace_iff, fourChi], fun h ↦ by cases hmulSq_eq _ h⟩,
        ⟨by simp [mem_nullSpace_iff, fourChi], fun h ↦ by cases hmulSq_eq _ h⟩⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false,
        not_and, not_forall]
      intro _
      refine ⟨.one, by simp [hcompl], .one, by simp [hcompl], fun h1 _ _ ↦ ?_⟩
      rw [Set.mem_sdiff] at h1
      apply h1.2
      rw [mem_mulSq_iff]
      exact ⟨.zeroA, by simp [mem_nullSpace_iff, fourChi],
        .zeroA, by simp [mem_nullSpace_iff, fourChi], rfl⟩
  have hdata : IsEbanksExtension fourChi fourA fourRho := by
    rw [isEbanksExtension_iff]
    refine ⟨hχ_exp, ?_, ?_, ?_⟩
    · rw [isAddHomOn_iff]
      intro x _ y _
      simp [fourA]
    · intro x hx y hy
      rw [hnull, hprime] at hx
      rw [hcompl, Set.mem_singleton_iff] at hy
      subst hy
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      rcases hx with ⟨rfl | rfl | rfl, hne1, hne2⟩
      · exact False.elim (hne1 rfl)
      · exact False.elim (hne2 rfl)
      · have hm1 : FourElemMonoid.absZero * .one = .absZero := rfl
        have hm2 : FourElemMonoid.one * .absZero = .absZero := rfl
        rw [hm1, hm2, hprime]
        simp
    · intro x hx y hy
      rw [hprime] at hx
      rw [hcompl, Set.mem_singleton_iff] at hy
      subst hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · have hm1 : FourElemMonoid.zeroA * .one = .zeroA := rfl
        have hm2 : FourElemMonoid.one * .zeroA = .zeroA := rfl
        rw [hm1, hm2]
        exact ⟨(mul_one (1 : ℂ)).symm, (one_mul (1 : ℂ)).symm⟩
      · have hm1 : FourElemMonoid.zeroB * .one = .zeroB := rfl
        have hm2 : FourElemMonoid.one * .zeroB = .zeroB := rfl
        rw [hm1, hm2]
        exact ⟨(mul_one (-1 : ℂ)).symm, (one_mul (-1 : ℂ)).symm⟩
  have hΨ_eval :
      ebanksPsi fourChi fourA fourRho .one = 0 ∧
      ebanksPsi fourChi fourA fourRho .zeroA = 1 ∧
      ebanksPsi fourChi fourA fourRho .zeroB = -1 ∧
      ebanksPsi fourChi fourA fourRho .absZero = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ebanksPsi_of_not_mem_nullSpace (by simp [mem_nullSpace_iff, fourChi])]
      simp [fourA]
    · rw [ebanksPsi_of_mem_ebanksPrimeSet (by simp [hprime])]
      simp [fourRho]
    · rw [ebanksPsi_of_mem_ebanksPrimeSet (by simp [hprime])]
      simp [fourRho]
    · rw [ebanksPsi_of_mem_nullSpace_diff (by simp [hnull, hprime])]
  let f : FourElemMonoid → ℂ := ebanksPsi fourChi fourA fourRho
  let g : FourElemMonoid → ℂ := fourChi
  have hsol7 : KannappanSineSubSol7 fourSigma .one f g := by
    refine ⟨0, 0, 1, fourChi, fourA, fourRho, one_ne_zero, by norm_num, hdata, ?_, ?_, ?_, ?_,
      by simp [fourChi], by simp [fourA], ?_, ?_⟩
    · intro h0
      have h1 := congr_fun h0 .zeroA
      simp [hΨ_eval.2.1] at h1
    · intro x
      cases x <;> rfl
    · intro x _
      simp [fourA]
    · intro x _
      cases x <;> simp [fourRho, fourSigma]
    · intro x
      simp [f]
    · intro x
      simp [g]
  refine ⟨f, g, ?_, ?_, hsol7, ?_⟩
  · exact theorem_5_1_sufficiency fourSigma_involutive
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsol7))))))
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congr_fun hc .one
    have h0 := congr_fun hc .zeroA
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      at h1 h0
    change c 0 * ebanksPsi fourChi fourA fourRho .one + c 1 * fourChi .one = 0 at h1
    change c 0 * ebanksPsi fourChi fourA fourRho .zeroA + c 1 * fourChi .zeroA = 0 at h0
    rw [hΨ_eval.1] at h1
    rw [hΨ_eval.2.1] at h0
    change c 0 * 0 + c 1 * 1 = 0 at h1
    change c 0 * 1 + c 1 * 0 = 0 at h0
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.mk_one]
      linear_combination h0
    · dsimp only [Fin.zero_eta, Fin.mk_one]
      linear_combination h1
  · rintro ⟨α, c, δ, χ, A, ρ, -, had_ne, hdata', ⟨x₀, hx₀_compl, hAx₀⟩, -, -, -, hχ1, hA1,
      -, -⟩
    rw [isEbanksExtension_iff] at hdata'
    have hA_add := (isAddHomOn_iff (nullSpace χ)ᶜ A).mp hdata'.2.1
    have hone_ne : χ .one ≠ 0 := by
      rw [hχ1]
      exact one_div_ne_zero had_ne
    have hone_compl : FourElemMonoid.one ∈ (nullSpace χ)ᶜ :=
      (mem_compl_nullSpace_iff χ .one).mpr hone_ne
    have hone_mul : FourElemMonoid.one * FourElemMonoid.one = .one := rfl
    have hA_one_zero : A .one = 0 := by
      have ha := hA_add .one hone_compl .one hone_compl
      rw [hone_mul] at ha
      linear_combination -ha
    have hα0 : α = 0 := by
      rw [hA_one_zero] at hA1
      have hnum : -α = 0 := (div_eq_zero_iff.mp hA1.symm).resolve_right had_ne
      linear_combination -hnum
    cases x₀
    · exact hAx₀ hA_one_zero
    · exfalso
      have hx₀_ne : χ .zeroA ≠ 0 := (mem_compl_nullSpace_iff χ .zeroA).mp hx₀_compl
      have habs : FourElemMonoid.zeroA * FourElemMonoid.zeroA = .absZero := rfl
      have habs2 : FourElemMonoid.absZero * .zeroA = .absZero := rfl
      have h2 := χ.map_mul .zeroA .zeroA
      have h3 := χ.map_mul .absZero .zeroA
      rw [habs] at h2
      rw [habs2] at h3
      rw [h2] at h3
      have h1 : χ .zeroA * χ .zeroA * (χ .zeroA - 1) = 0 := by
        linear_combination -h3
      have hza1 : χ .zeroA = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hx₀_ne hx₀_ne))
      rw [hza1, one_mul] at h2
      have habs_compl : FourElemMonoid.absZero ∈ (nullSpace χ)ᶜ := by
        rw [mem_compl_nullSpace_iff, h2]
        exact one_ne_zero
      have ha2 := hA_add .absZero habs_compl .zeroA hx₀_compl
      rw [habs2] at ha2
      apply hAx₀
      linear_combination -ha2
    · exfalso
      have hx₀_ne : χ .zeroB ≠ 0 := (mem_compl_nullSpace_iff χ .zeroB).mp hx₀_compl
      have habs : FourElemMonoid.zeroB * FourElemMonoid.zeroB = .absZero := rfl
      have habs2 : FourElemMonoid.absZero * .zeroB = .absZero := rfl
      have h2 := χ.map_mul .zeroB .zeroB
      have h3 := χ.map_mul .absZero .zeroB
      rw [habs] at h2
      rw [habs2] at h3
      rw [h2] at h3
      have h1 : χ .zeroB * χ .zeroB * (χ .zeroB - 1) = 0 := by
        linear_combination -h3
      have hzb1 : χ .zeroB = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hx₀_ne hx₀_ne))
      rw [hzb1, one_mul] at h2
      have habs_compl : FourElemMonoid.absZero ∈ (nullSpace χ)ᶜ := by
        rw [mem_compl_nullSpace_iff, h2]
        exact one_ne_zero
      have ha2 := hA_add .absZero habs_compl .zeroB hx₀_compl
      rw [habs2] at ha2
      apply hAx₀
      linear_combination -ha2
    · exfalso
      have hx₀_ne : χ .absZero ≠ 0 := (mem_compl_nullSpace_iff χ .absZero).mp hx₀_compl
      have h2 := χ.map_mul .absZero .absZero
      have habs : FourElemMonoid.absZero * .absZero = .absZero := rfl
      rw [habs] at h2
      have habs1 : χ .absZero = 1 := by
        have : χ .absZero * (χ .absZero - 1) = 0 := by linear_combination h2.symm
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx₀_ne)
      have ha1 := hA_add .absZero hx₀_compl .absZero hx₀_compl
      rw [habs] at ha1
      apply hAx₀
      linear_combination -ha1

end Erratum1

section Erratum2

/-- **Erratum 2 Counterexample**: On `Multiplicative ℤ` with `σ(n) = -n`, `z₀ = 1`, `λ = 1`,
`χ(n) = 2^n`, and `(α, δ, b, c) = (-9/2, 5/4, 3, 0)`, the repaired formula in Theorem 6.1(6)
(with `2 * b * δ = 15/2`) satisfies `IsKannappanSineSubVariantEq`, whereas replacing `2 * b * δ`
by the printed `2 * b * β` (for `β = 1`, i.e. coefficient `6`) violates the equation at
`(x, y) = (0, 0)`. -/
theorem erratum_2_thm6_1_family6_beta_vs_delta :
    let σ : Multiplicative ℤ ≃* Multiplicative ℤ :=
      (AddEquiv.neg ℤ).toMultiplicative
    let χ : Multiplicative ℤ →ₙ* ℂ :=
      { toFun := fun n ↦ (2 : ℂ) ^ (Multiplicative.toAdd n)
        map_mul' := fun m n ↦ by
          change (2 : ℂ) ^ (Multiplicative.toAdd m + Multiplicative.toAdd n) =
            (2 : ℂ) ^ (Multiplicative.toAdd m) * (2 : ℂ) ^ (Multiplicative.toAdd n)
          rw [zpow_add₀ (by norm_num)] }
    let f_repaired : Multiplicative ℤ → ℂ := fun n ↦
      (-9 / 2 + 1) * (χ n + χ (σ n)) / (2 * (5 / 4)) +
        (0 * (-9 / 2 + 1) + 2 * 3 * (5 / 4)) * (χ n - χ (σ n)) / (2 * (5 / 4))
    let f_printed_beta1 : Multiplicative ℤ → ℂ := fun n ↦
      (-9 / 2 + 1) * (χ n + χ (σ n)) / (2 * (5 / 4)) +
        (0 * (-9 / 2 + 1) + 2 * 3 * 1) * (χ n - χ (σ n)) / (2 * (5 / 4))
    let g : Multiplicative ℤ → ℂ := fun n ↦
      (χ n + χ (σ n)) / (2 * (5 / 4)) + 0 * (χ n - χ (σ n)) / (2 * (5 / 4))
    IsKannappanSineSubVariantEq σ (Multiplicative.ofAdd 1) 1 f_repaired g ∧
      ¬ IsKannappanSineSubVariantEq σ (Multiplicative.ofAdd 1) 1 f_printed_beta1 g := by
  intro σ χ f_repaired f_printed_beta1 g
  refine ⟨?_, ?_⟩
  · apply theorem_6_1_sufficiency (fun n ↦ Multiplicative.toAdd.injective (neg_neg _))
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨-9 / 2, 5 / 4, 3, 0, χ, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        ?_, ?_, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩)))))
    · rw [isExponential_iff]
      refine ⟨Multiplicative.ofAdd 0, ?_⟩
      change (2 : ℂ) ^ (0 : ℤ) ≠ 0
      norm_num
    · refine ⟨Multiplicative.ofAdd 1, ?_⟩
      change (2 : ℂ) ^ (-1 : ℤ) ≠ (2 : ℂ) ^ (1 : ℤ)
      norm_num
    · change (2 : ℂ) ^ (1 : ℤ) = 2 * 3 / ((-9 / 2) * (1 + 0) + 2 * 3 * (5 / 4))
      norm_num
    · change (2 : ℂ) ^ (-1 : ℤ) = 2 * 3 / ((-9 / 2) * (0 - 1) + 2 * 3 * (5 / 4))
      norm_num
  · intro heq
    have h00 := (isKannappanSineSubVariantEq_iff σ (Multiplicative.ofAdd 1) 1
      f_printed_beta1 g).mp heq (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 0)
    change (-9 / 2 + 1) * ((2 : ℂ) ^ (1 : ℤ) + (2 : ℂ) ^ (-1 : ℤ)) / (2 * (5 / 4)) +
        (0 * (-9 / 2 + 1) + 2 * 3 * 1) * ((2 : ℂ) ^ (1 : ℤ) - (2 : ℂ) ^ (-1 : ℤ)) /
          (2 * (5 / 4)) =
      ((-9 / 2 + 1) * ((2 : ℂ) ^ (0 : ℤ) + (2 : ℂ) ^ (0 : ℤ)) / (2 * (5 / 4)) +
          (0 * (-9 / 2 + 1) + 2 * 3 * 1) * ((2 : ℂ) ^ (0 : ℤ) - (2 : ℂ) ^ (0 : ℤ)) /
            (2 * (5 / 4))) *
        (((2 : ℂ) ^ (0 : ℤ) + (2 : ℂ) ^ (0 : ℤ)) / (2 * (5 / 4)) +
          0 * ((2 : ℂ) ^ (0 : ℤ) - (2 : ℂ) ^ (0 : ℤ)) / (2 * (5 / 4))) -
      ((-9 / 2 + 1) * ((2 : ℂ) ^ (0 : ℤ) + (2 : ℂ) ^ (0 : ℤ)) / (2 * (5 / 4)) +
          (0 * (-9 / 2 + 1) + 2 * 3 * 1) * ((2 : ℂ) ^ (0 : ℤ) - (2 : ℂ) ^ (0 : ℤ)) /
            (2 * (5 / 4))) *
        (((2 : ℂ) ^ (0 : ℤ) + (2 : ℂ) ^ (0 : ℤ)) / (2 * (5 / 4)) +
          0 * ((2 : ℂ) ^ (0 : ℤ) - (2 : ℂ) ^ (0 : ℤ)) / (2 * (5 / 4))) +
      1 * (((2 : ℂ) ^ (1 : ℤ) + (2 : ℂ) ^ (-1 : ℤ)) / (2 * (5 / 4)) +
          0 * ((2 : ℂ) ^ (1 : ℤ) - (2 : ℂ) ^ (-1 : ℤ)) / (2 * (5 / 4))) at h00
    norm_num at h00

end Erratum2

section Erratum3

/-- **Erratum 3 Counterexample**: On `ExampleSemigroup = Multiplicative (ℕ+ × ℕ+)` with
`z₀ = mkEx 1 3` (`s₀ = 1, t₀ = 3`, so `s₀ ≠ t₀`), taking `(a₁, a₂) = (1, -1)` yields an
exponential `χ(x, y) = (-1)^y` with `χ ∘ σ ≠ χ` and `χ(z₀) = χ(σ(z₀)) = -1`, so solution
family (4) of Theorem 5.1 IS inhabited on `ExampleSemigroup` when `s₀ ≠ t₀` and
`|s₀ - t₀| = 2`. -/
theorem erratum_3_example_7_1_family4_diff_two :
    ∃ (f g : ExampleSemigroup → ℂ),
      IsKannappanSineSubEq exampleSigma (mkEx 1 3) f g ∧
      LinearIndependent ℂ ![f, g] ∧
      KannappanSineSubSol4 exampleSigma (mkEx 1 3) f g := by
  let χ := exampleExp 1 (-1)
  let f : ExampleSemigroup → ℂ := fun w ↦ 1 * (χ w - χ (exampleSigma w))
  let g : ExampleSemigroup → ℂ := fun w ↦
    (χ w + χ (exampleSigma w)) / (2 * (-1)) + 0 * (χ w - χ (exampleSigma w)) / (2 * (-1))
  have hsol4 : KannappanSineSubSol4 exampleSigma (mkEx 1 3) f g := by
    refine ⟨-1, 1, 0, χ, by norm_num, one_ne_zero,
      exampleExp_isExponential one_ne_zero (by norm_num), ?_, ?_, ?_,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    · refine ⟨mkEx 1 2, ?_⟩
      simp [χ, exampleSigma_mkEx, exampleExp_mkEx]
      norm_num
    · simp [χ, exampleExp_mkEx]
      norm_num
    · simp [χ, exampleSigma_mkEx, exampleExp_mkEx]
  refine ⟨f, g, ?_, ?_, hsol4⟩
  · exact theorem_5_1_sufficiency exampleSigma_involutive
      (Or.inr (Or.inr (Or.inr (Or.inl hsol4))))
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h11 := congr_fun hc (mkEx 1 1)
    have h12 := congr_fun hc (mkEx 1 2)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      f, g, χ, exampleSigma_mkEx, exampleExp_mkEx, PNat.val_ofNat] at h11 h12
    norm_num at h11 h12
    fin_cases i
    · exact h12
    · exact h11

end Erratum3

end Papers.arxiv_2401_06147
