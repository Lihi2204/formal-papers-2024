module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_10682.CongruenceLifting

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Strong Approximation for the Hecke-5 Group and Local Admissibility

Second half of the local reduction theory of the Hecke-5 triangle group `Γ ≤ SL₂(ℤ[φ])` and
semigroup `Γ⁺` from Kontorovich and Zhang (`arXiv:2409.10682`, Section `sec:strongApprox` and
Theorem `thm:Local`): squarefree strong approximation modulo integers coprime to `6` (`lem:1619`),
multiplicativity and congruence lifting above `gcd(q, 12)` with exact index `72` at modulus `12`
(`thm:1608`), and the local admissibility characterization (`thm:Local`).

## Main declarations

* `conj_matB_coprime_two`, `squarefree_strong_approx`: surjectivity modulo integers coprime to `6`.
* `gammaModCRT`, `gammaMod_twelve_crt`, `gammaMod_crt_equiv`, `gamma_lifting_gcd_twelve`,
  `gammaLiftingQuotientEquiv`, `card_goldenSLMod_two`, `card_goldenSLMod_three`,
  `card_gammaMod_two`, `card_goldenSLMod_four`, `card_gammaMod_four`, `card_gammaMod_three`,
  `index_gammaMod_twelve`: multiplicativity, congruence lifting above `gcd(q, 12)`, and index `72`.
* `isAdmissible_iff_even`, `asymmetric_admissible_iff_even`: local admissibility characterization.

## Source correspondence

Corresponds to `arXiv:2409.10682` (`Submit.tex`): Section `sec:strongApprox` (labels `1608`,
`1619`) and Theorem `thm:Local` (`Submit.tex:100–102, 214–223, 287–317`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10682

open scoped Matrix QuadraticAlgebra

/-! ### Section 1: Strong approximation modulo integers coprime to `6` -/

private lemma goldenSLMod_subsingleton_one : Subsingleton (GoldenSLMod 1) :=
  ⟨fun _ _ ↦ Matrix.SpecialLinearGroup.ext _ _ fun _ _ ↦ QuadraticAlgebra.ext
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

private lemma coprime_ordProj_div {q p : ℕ} (hq : 1 ≤ q) (hp : p.Prime) :
    Nat.Coprime (p ^ q.factorization p) (q / p ^ q.factorization p) :=
  (hp.coprime_iff_not_dvd.mpr fun hpb ↦ by
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hq)).mp
      (by rw [pow_succ, ← Nat.mul_div_cancel' (Nat.ordProj_dvd q p)]; exact mul_dvd_mul_left _ hpb)
    omega).pow_left _

private lemma zmod_mul_inv_of_coprime {q a : ℕ} (h : Nat.Coprime a q) :
    (a : ZMod q) * (a : ZMod q)⁻¹ = 1 := by
  rcases (ZMod.isUnit_iff_coprime a q).mpr h with ⟨v, hv⟩
  rw [← hv, ZMod.inv_coe_unit, Units.mul_inv]

/-- Exact conjugation identity in `SL₂(ℤ[φ]/(q))` for odd `q ≥ 1`: letting
`M = [A, B] · A^{4⁻¹ mod q}`, one has `M⁻¹ B M = E₂₁(48 + 80 φ)` modulo `q`. -/
theorem conj_matB_coprime_two {q : ℕ} (hq : 1 ≤ q) (h2 : Nat.Coprime q 2) :
    let u : ℕ := ((4 : ZMod q)⁻¹).val
    let M : GoldenSLMod q := redSL q (matA * matB * matA⁻¹ * matB⁻¹ * matA ^ u)
    M⁻¹ * redSL q matB * M = elemE21 ⟨48, 80⟩ := by
  have : NeZero q := ⟨by omega⟩; set w : ZMod q := (4 : ZMod q)⁻¹
  have hw : 4 * w = 1 := by
    simpa only [Nat.cast_ofNat] using zmod_mul_inv_of_coprime
      (show Nat.Coprime 4 q by simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2.symm.pow_left 2)
  intro u M; have hu : (u : ZMod q) = w := ZMod.natCast_zmod_val _
  have hcomm : (matA * matB * matA⁻¹ * matB⁻¹).1 =
      Matrix.of ![![⟨4, 4⟩, ⟨-1, -2⟩], ![⟨1, 2⟩, ⟨0, -1⟩]] := by
    have h := commutator_matA_matB 1 1; simp only [zpow_one, zpow_neg_one] at h; rw [h]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pow_succ]
  have hAu : (redSL q (matA ^ u)).1 = Matrix.of ![![1, ⟨0, w⟩], ![0, 1]] := by
    apply Matrix.ext; intro i j; rw [redSL_apply_entry, matA_pow]
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp [hu]
  have hM : M.1 = Matrix.of ![![⟨4, 4⟩, 0], ![⟨1, 2⟩, ⟨2 * w, -w⟩]] := by
    have hMmul : M.1 = (redSL q (matA * matB * matA⁻¹ * matB⁻¹)).1 * (redSL q (matA ^ u)).1 := by
      change (redSL q ((matA * matB * matA⁻¹ * matB⁻¹) * matA ^ u)).1 = _; rw [map_mul]; rfl
    rw [hMmul, hAu]; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, redSL_apply_entry,
        hcomm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        redMod_re, redMod_im, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_ofNat,
        Int.cast_neg, Int.cast_one, Int.cast_zero];
       solve | ring | linear_combination hw | linear_combination 2 * hw)
  have hMinv : M⁻¹.1 = Matrix.of ![![⟨2 * w, -w⟩, 0], ![⟨-1, -2⟩, ⟨4, 4⟩]] := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
      simp [Matrix.adjugate_fin_two, hM]
  have hB : (redSL q matB).1 = Matrix.of ![![1, 0], ![⟨0, 1⟩, 1]] := by
    apply Matrix.ext; intro i j; rw [redSL_apply_entry]
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, hMinv, hB, hM, elemE21_coe, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero,
      QuadraticAlgebra.im_zero];
     solve | ring | linear_combination 2 * hw | linear_combination hw)

/-- Strong approximation modulo integers coprime to `6`: for every `q ≥ 1` with `gcd(q, 6) = 1`,
the modular reduction `Γ (mod q)` equals the full group `SL₂(ℤ[φ]/(q))`. -/
theorem squarefree_strong_approx {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime q 6) :
    gammaMod q = ⊤ := by
  have : NeZero q := ⟨by omega⟩
  have h2 : Nat.Coprime q 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 6)
  have h3 : Nat.Coprime q 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 6)
  have h48mul : (48 : ZMod q) * (48 : ZMod q)⁻¹ = 1 := by
    simpa only [Nat.cast_ofNat] using zmod_mul_inv_of_coprime (show Nat.Coprime 48 q by
      simpa [show (48 : ℕ) = 2 ^ 4 * 3 by decide] using (h2.symm.pow_left 4).mul_left h3.symm)
  have he48_80 : (elemE21 ⟨48, 80⟩ : GoldenSLMod q) ∈ gammaMod q := by
    set u : ℕ := ((4 : ZMod q)⁻¹).val; set γM := matA * matB * matA⁻¹ * matB⁻¹ * matA ^ u
    have hγM : γM ∈ heckeGroup := mul_mem (mul_mem (mul_mem (mul_mem matA_mem_heckeGroup
      matB_mem_heckeGroup) (inv_mem matA_mem_heckeGroup)) (inv_mem matB_mem_heckeGroup))
      (pow_mem matA_mem_heckeGroup u)
    refine (mem_gammaMod_iff q _).mpr ⟨γM⁻¹ * matB * γM,
      mul_mem (mul_mem (inv_mem hγM) matB_mem_heckeGroup) hγM, ?_⟩
    rw [map_mul, map_mul, map_inv]; exact conj_matB_coprime_two hq h2
  have heB : (elemE21 ⟨0, 1⟩ : GoldenSLMod q) ∈ gammaMod q :=
    (mem_gammaMod_iff q _).mpr ⟨matB, matB_mem_heckeGroup,
      Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
        rw [redSL_apply_entry]; fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp⟩
  have he48 : (elemE21 ⟨48, 0⟩ : GoldenSLMod q) ∈ gammaMod q := by
    have h80 : (elemE21 ⟨0, 80⟩ : GoldenSLMod q) ∈ gammaMod q :=
      (show (elemE21 ⟨0, 1⟩ : GoldenSLMod q) ^ (80 : ℕ) = elemE21 ⟨0, 80⟩ by
        rw [elemE21_pow]; congr 1; ext <;> simp) ▸ pow_mem heB 80
    exact (show (elemE21 ⟨48, 80⟩ : GoldenSLMod q) * (elemE21 ⟨0, 80⟩)⁻¹ = elemE21 ⟨48, 0⟩ by
      rw [elemE21_inv, elemE21_mul]; congr 1; ext <;> simp) ▸ mul_mem he48_80 (inv_mem h80)
  have he1 : (elemE21 ⟨1, 0⟩ : GoldenSLMod q) ∈ gammaMod q := by
    set v : ℕ := ((48 : ZMod q)⁻¹).val
    have hv : (v : ZMod q) * 48 = 1 := by
      dsimp only [v]; rw [ZMod.natCast_zmod_val, mul_comm]; exact h48mul
    exact (show (elemE21 ⟨48, 0⟩ : GoldenSLMod q) ^ v = elemE21 ⟨1, 0⟩ by
      rw [elemE21_pow]; congr 1; ext <;> simp [hv]) ▸ pow_mem he48 v
  have hall21 : ∀ x : GoldenMod q, elemE21 x ∈ gammaMod q := fun x ↦ by
    have hnat : ∀ n : ℕ, (n : GoldenMod q) = ⟨(n : ZMod q), 0⟩ := fun n ↦ by ext <;> simp
    have hx : elemE21 x = (elemE21 ⟨1, 0⟩) ^ x.re.val * (elemE21 ⟨0, 1⟩) ^ x.im.val := by
      rw [elemE21_pow, elemE21_pow, elemE21_mul, hnat, hnat]; congr 1
      apply QuadraticAlgebra.ext <;> simp
    exact hx ▸ mul_mem (pow_mem he1 _) (pow_mem heB _)
  have hall12 : ∀ x : GoldenMod q, elemE12 x ∈ gammaMod q := fun x ↦ by
    obtain ⟨γ, hγ, hred⟩ := (mem_gammaMod_iff q _).mp (hall21 x)
    refine (mem_gammaMod_iff q _).mpr ⟨slTranspose γ, slTranspose_mem_heckeGroup hγ, ?_⟩
    rw [show redSL q (slTranspose γ) = (redSL q γ).transpose from
      Matrix.SpecialLinearGroup.ext _ _ fun _ _ ↦ rfl, hred, transpose_elemE21]
  rw [eq_top_iff, ← sl2_generated_by_elementary hq, elemSubgroup_def, Subgroup.closure_le]
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> [exact hall12 x; exact hall21 x]

/-! ### Section 2: Prime-power multiplicativity, congruence lifting, and exact index `72` -/

private lemma redSLOfDvd_mem_gammaMod {m n : ℕ} (h : m ∣ n) {g : GoldenSLMod n}
    (hg : g ∈ gammaMod n) : redSLOfDvd h g ∈ gammaMod m := by
  obtain ⟨γ, hγ, hγg⟩ := (mem_gammaMod_iff n g).mp hg
  exact (mem_gammaMod_iff m _).mpr
    ⟨γ, hγ, hγg ▸ (DFunLike.congr_fun (redSLOfDvd_comp_redSL h) γ).symm⟩

private lemma exists_mem_principalCongruenceGamma_redSL_eq {a b : ℕ} (hb : 1 ≤ b)
    (h : Nat.Coprime a b) {g : GoldenSLMod b} (hg : g ∈ gammaMod b) :
    ∃ γ ∈ principalCongruenceGamma a, redSL b γ = g := by
  have : NeZero b := ⟨by omega⟩; set k : ℕ := ((a : ZMod b)⁻¹).val
  have hak : (a : ZMod b) * (k : ZMod b) = 1 := by
    rw [ZMod.natCast_zmod_val]; exact zmod_mul_inv_of_coprime h
  have hle : heckeGroup ≤ ((principalCongruenceGamma a).map (redSL b)).comap (redSL b) := by
    rw [heckeGroup_eq_closure_matA_matB, Subgroup.closure_le]; rintro _ (rfl | rfl)
    · refine ⟨matA ^ (a * k), (mem_principalCongruenceGamma_iff a _).mpr
        ⟨pow_mem matA_mem_heckeGroup _, (mem_principalCongruenceG_iff a _).mpr
          (Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
            rw [redSL_apply_entry, matA_pow]
            fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp)⟩,
        Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
          rw [redSL_apply_entry, redSL_apply_entry, matA_pow]
          fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp [hak]⟩
    · refine ⟨matB ^ (a * k), (mem_principalCongruenceGamma_iff a _).mpr
        ⟨pow_mem matB_mem_heckeGroup _, (mem_principalCongruenceG_iff a _).mpr
          (Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
            rw [redSL_apply_entry, matB_pow]
            fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp)⟩,
        Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
          rw [redSL_apply_entry, redSL_apply_entry, matB_pow]
          fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp [hak]⟩
  obtain ⟨γ, hγ, rfl⟩ := (mem_gammaMod_iff b g).mp hg; exact hle hγ

/-- Chinese Remainder Theorem isomorphism `Γ (mod m * n) ≃* Γ (mod m) × Γ (mod n)` for coprime
positive moduli `m, n`. -/
noncomputable def gammaModCRT {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Nat.Coprime m n) :
    gammaMod (m * n) ≃* gammaMod m × gammaMod n :=
  MulEquiv.ofBijective
    ({ toFun := fun g ↦
        (⟨redSLOfDvd (dvd_mul_right m n) g.1, by exact redSLOfDvd_mem_gammaMod _ g.2⟩,
         ⟨redSLOfDvd (dvd_mul_left n m) g.1, by exact redSLOfDvd_mem_gammaMod _ g.2⟩)
       map_one' := Prod.ext (Subtype.ext (map_one _)) (Subtype.ext (map_one _))
       map_mul' := fun _ _ ↦
        Prod.ext (Subtype.ext (map_mul _ _ _)) (Subtype.ext (map_mul _ _ _)) } :
      gammaMod (m * n) →* gammaMod m × gammaMod n)
    (by
      refine ⟨fun _ _ heq ↦ Subtype.ext <| (goldenSLModCRT h).injective <|
        Prod.ext (congrArg (fun p ↦ p.1.1) heq) (congrArg (fun p ↦ p.2.1) heq), ?_⟩
      rintro ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
      obtain ⟨γ₁, hγ₁, h1⟩ := exists_mem_principalCongruenceGamma_redSL_eq hm h.symm hg₁
      obtain ⟨γ₂, hγ₂, h2⟩ := exists_mem_principalCongruenceGamma_redSL_eq hn h hg₂
      obtain ⟨hγ₁H, hγ₁G⟩ := (mem_principalCongruenceGamma_iff n γ₁).mp hγ₁
      obtain ⟨hγ₂H, hγ₂G⟩ := (mem_principalCongruenceGamma_iff m γ₂).mp hγ₂
      refine ⟨⟨redSL (m * n) (γ₁ * γ₂), (mem_gammaMod_iff _ _).mpr
        ⟨γ₁ * γ₂, mul_mem hγ₁H hγ₂H, rfl⟩⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change ((redSLOfDvd (dvd_mul_right m n)).comp (redSL (m * n))) (γ₁ * γ₂) = g₁
        rw [redSLOfDvd_comp_redSL, map_mul, h1, (mem_principalCongruenceG_iff m γ₂).mp hγ₂G,
          mul_one]
      · change ((redSLOfDvd (dvd_mul_left n m)).comp (redSL (m * n))) (γ₁ * γ₂) = g₂
        rw [redSLOfDvd_comp_redSL, map_mul, (mem_principalCongruenceG_iff n γ₁).mp hγ₁G, h2,
          one_mul])

/-- Chinese Remainder Theorem splitting `Γ (mod 12) ≃* Γ (mod 4) × Γ (mod 3)`. -/
noncomputable def gammaMod_twelve_crt : gammaMod 12 ≃* gammaMod 4 × gammaMod 3 :=
  gammaModCRT (by decide) (by decide) (by decide : Nat.Coprime 4 3)

/-- Prime-power CRT multiplicativity
`Γ (mod q) ≃* ∏_{p ∣ q} Γ (mod p^{v_p(q)})` for every `q ≥ 1`. -/
noncomputable def gammaMod_crt_equiv {q : ℕ} (hq : 1 ≤ q) :
    gammaMod q ≃* ∀ p : q.primeFactors, gammaMod (p.1 ^ q.factorization p.1) :=
  MulEquiv.ofBijective
    ({ toFun := fun g p ↦ ⟨redSLOfDvd (Nat.ordProj_dvd q p.1) g.1,
        by exact redSLOfDvd_mem_gammaMod _ g.2⟩
       map_one' := funext fun _ ↦ Subtype.ext (map_one _)
       map_mul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_mul _ _ _) } :
      gammaMod q →* ∀ p : q.primeFactors, gammaMod (p.1 ^ q.factorization p.1))
    (by
      refine ⟨fun _ _ heq ↦ Subtype.ext <| (goldenSLModPrimePowerEquiv hq).injective <|
        funext fun p ↦ congrArg (fun f ↦ (f p).1) heq, fun target ↦ ?_⟩
      classical
      have hind : ∀ s : Finset ℕ, (hs : s ⊆ q.primeFactors) →
          ∃ γ ∈ heckeGroup,
            (∀ p (hp : p ∈ s), redSL (p ^ q.factorization p) γ = (target ⟨p, hs hp⟩).1) ∧
            (∀ p ∈ q.primeFactors, p ∉ s → redSL (p ^ q.factorization p) γ = 1) := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          intro _; exact ⟨1, one_mem _, fun _ hp ↦ absurd hp (Finset.notMem_empty _),
            fun _ _ _ ↦ map_one _⟩
        | @insert p s hps ih =>
          intro hs
          have hpq : p ∈ q.primeFactors := hs (Finset.mem_insert_self p s)
          have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
          obtain ⟨γs, hγs, hs1, hs2⟩ := ih (Finset.Subset.trans (Finset.subset_insert p s) hs)
          set a := p ^ q.factorization p; set b := q / a
          have hab : a * b = q := Nat.mul_div_cancel' (Nat.ordProj_dvd q p)
          obtain ⟨γp, hγp, hγp_eq⟩ := exists_mem_principalCongruenceGamma_redSL_eq
            (Nat.one_le_pow _ _ hp.pos) (coprime_ordProj_div hq hp).symm (target ⟨p, hpq⟩).2
          obtain ⟨hγpH, hγpG⟩ := (mem_principalCongruenceGamma_iff b γp).mp hγp
          have hr_one : ∀ r ∈ q.primeFactors, r ≠ p → redSL (r ^ q.factorization r) γp = 1 := by
            intro r hr hrp
            have hqr : r ^ q.factorization r ∣ a * b := hab.symm ▸ Nat.ordProj_dvd q r
            have hrdvd : r ^ q.factorization r ∣ b :=
              (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr) hp).mpr hrp).pow _ _
                ).dvd_of_dvd_mul_left hqr
            exact (mem_principalCongruenceG_iff _ γp).mp (principalCongruenceG_anti hrdvd hγpG)
          refine ⟨γs * γp, mul_mem hγs hγpH, fun r hr ↦ ?_, fun r hr hrns ↦ ?_⟩
          · rcases Finset.mem_insert.mp hr with rfl | hrs
            · rw [map_mul, hs2 r hpq hps, one_mul, hγp_eq]
            · rw [map_mul, hs1 r hrs, hr_one r (hs hr) (fun h ↦ hps (h ▸ hrs)), mul_one]
          · rw [map_mul, hs2 r hr (fun h ↦ hrns (Finset.mem_insert_of_mem h)),
              hr_one r hr (fun h ↦ hrns (h ▸ Finset.mem_insert_self p s)), one_mul]
      obtain ⟨γ, hγ, hγ1, _⟩ := hind q.primeFactors (Finset.Subset.refl _)
      refine ⟨⟨redSL q γ, (mem_gammaMod_iff q _).mpr ⟨γ, hγ, rfl⟩⟩, funext fun p ↦ Subtype.ext ?_⟩
      change ((redSLOfDvd (Nat.ordProj_dvd q p.1)).comp (redSL q)) γ = (target p).1
      rw [redSLOfDvd_comp_redSL, hγ1 p.1 p.2])

private lemma mem_gammaMod_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : Nat.Coprime m n) {g : GoldenSL}
    (h1 : redSL m g ∈ gammaMod m) (h2 : redSL n g ∈ gammaMod n) :
    redSL (m * n) g ∈ gammaMod (m * n) := by
  obtain ⟨⟨x, hx⟩, hxeq⟩ := (gammaModCRT hm hn h).surjective (⟨redSL m g, h1⟩, ⟨redSL n g, h2⟩)
  have hgx : redSL (m * n) g = x := (goldenSLModCRT h).injective (Prod.ext
    ((DFunLike.congr_fun (redSLOfDvd_comp_redSL _) g).trans (congrArg (fun p ↦ p.1.1) hxeq).symm)
    ((DFunLike.congr_fun (redSLOfDvd_comp_redSL _) g).trans (congrArg (fun p ↦ p.2.1) hxeq).symm))
  exact hgx ▸ hx

/-- Congruence lifting above `gcd(q, 12)`: for every `q ≥ 1`, every element of `G(gcd(q, 12))`
agrees modulo `q` with an element of `Γ(gcd(q, 12))`. -/
theorem gamma_lifting_gcd_twelve {q : ℕ} (hq : 1 ≤ q) :
    ∀ g ∈ principalCongruenceG (Nat.gcd q 12),
      ∃ γ ∈ principalCongruenceGamma (Nat.gcd q 12), redSL q γ = redSL q g := by
  intro g hg
  set e2 := q.factorization 2; set e3 := q.factorization 3
  set a := 2 ^ e2 * 3 ^ e3; set b := q / a; set q' := Nat.gcd q 12
  have ha_dvd : a ∣ q := ((by decide : Nat.Coprime 2 3).pow e2 e3).mul_dvd_of_dvd_of_dvd
    (Nat.ordProj_dvd q 2) (Nat.ordProj_dvd q 3)
  have hab : a * b = q := Nat.mul_div_cancel' ha_dvd
  have h2pos : 1 ≤ 2 ^ e2 := Nat.one_le_pow _ 2 (by decide)
  have h3pos : 1 ≤ 3 ^ e3 := Nat.one_le_pow _ 3 (by decide)
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) (Nat.mul_pos h2pos h3pos)
  have hb2 : Nat.Coprime b 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2b ↦ by
    have hpow : 2 ^ (e2 + 1) ∣ q := by
      rw [← hab, pow_succ, mul_assoc]; exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h2b _)
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hq)).mp hpow; omega).symm
  have hb3 : Nat.Coprime b 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3b ↦ by
    have hpow : 3 ^ (e3 + 1) ∣ q := by
      rw [← hab, pow_succ, mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ h3b) _
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.ne_of_gt hq)).mp hpow
    omega).symm
  have hm2 : redSL (2 ^ e2) g ∈ gammaMod (2 ^ e2) := by
    by_cases hle : e2 ≤ 2
    · have h2q' : 2 ^ e2 ∣ q' := Nat.dvd_gcd (Nat.ordProj_dvd q 2)
        (dvd_trans (Nat.pow_dvd_pow 2 hle) (by decide))
      rw [(mem_principalCongruenceG_iff _ g).mp (principalCongruenceG_anti h2q' hg)]
      exact one_mem _
    · have h4q' : 4 ∣ q' := Nat.dvd_gcd (dvd_trans (by
        simpa [show (4 : ℕ) = 2 ^ 2 by decide] using Nat.pow_dvd_pow 2 (by omega : 2 ≤ e2))
        (Nat.ordProj_dvd q 2)) (by decide)
      obtain ⟨γ, hγ, heq⟩ := two_adic_lifting (by omega : 2 ≤ e2) g
        (principalCongruenceG_anti h4q' hg)
      exact (mem_gammaMod_iff _ _).mpr ⟨γ, ((mem_principalCongruenceGamma_iff 4 γ).mp hγ).1, heq⟩
  have hm3 : redSL (3 ^ e3) g ∈ gammaMod (3 ^ e3) := by
    rcases eq_or_ne e3 0 with he0 | he0
    · rw [he0, pow_zero]
      have := goldenSLMod_subsingleton_one; rw [Subsingleton.elim (redSL 1 g) 1]; exact one_mem _
    · have h3q' : 3 ∣ q' := Nat.dvd_gcd (dvd_trans (dvd_pow_self 3 he0) (Nat.ordProj_dvd q 3))
        (by decide)
      have hrad : oddRadical (3 ^ e3) = 3 := by
        rw [oddRadical_def, Nat.Prime.factorization_pow Nat.prime_three,
          Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), pow_zero, one_mul,
          Nat.primeFactors_pow 3 he0, Nat.prime_three.primeFactors]
        decide
      obtain ⟨γ, hγ, heq⟩ := odd_prime_power_lifting h3pos g
        (hrad.symm ▸ principalCongruenceG_anti h3q' hg)
      exact (mem_gammaMod_iff _ _).mpr ⟨γ, ((mem_principalCongruenceGamma_iff _ γ).mp hγ).1, heq⟩
  have hmb : redSL b g ∈ gammaMod b := by
    rw [squarefree_strong_approx hb_pos ((show (6 : ℕ) = 2 * 3 by decide) ▸ hb2.mul_right hb3)]
    trivial
  have hmq : redSL q g ∈ gammaMod q := hab ▸ mem_gammaMod_mul_of_coprime (Nat.mul_pos h2pos h3pos)
    hb_pos ((hb2.symm.pow_left e2).mul_left (hb3.symm.pow_left e3))
    (mem_gammaMod_mul_of_coprime h2pos h3pos ((by decide : Nat.Coprime 2 3).pow e2 e3) hm2 hm3) hmb
  obtain ⟨γ, hγH, hγeq⟩ := (mem_gammaMod_iff q _).mp hmq
  refine ⟨γ, (mem_principalCongruenceGamma_iff q' γ).mpr
    ⟨hγH, (mem_principalCongruenceG_iff q' γ).mpr ?_⟩, hγeq⟩
  have h1 := DFunLike.congr_fun (redSLOfDvd_comp_redSL (Nat.gcd_dvd_left q 12)) γ
  have h2 := DFunLike.congr_fun (redSLOfDvd_comp_redSL (Nat.gcd_dvd_left q 12)) g
  exact h1.symm.trans ((congrArg (redSLOfDvd _) hγeq).trans
    (h2.trans ((mem_principalCongruenceG_iff q' g).mp hg)))

/-- Quotient group isomorphism `Γ(gcd(q, 12))/Γ(q) ≃* G(gcd(q, 12))/G(q)` for `q ≥ 1`. -/
noncomputable def gammaLiftingQuotientEquiv {q : ℕ} (hq : 1 ≤ q) :
    principalCongruenceGamma (Nat.gcd q 12) ⧸
        (principalCongruenceGamma q).subgroupOf (principalCongruenceGamma (Nat.gcd q 12)) ≃*
      principalCongruenceG (Nat.gcd q 12) ⧸
        (principalCongruenceG q).subgroupOf (principalCongruenceG (Nat.gcd q 12)) :=
  congruenceQuotientEquiv (gamma_lifting_gcd_twelve hq)

/-! #### Exact cardinalities at `q = 2, 3, 4` and index `72` at `q = 12` -/

private def qConj {R : Type*} [CommRing R] (z : QuadraticAlgebra R 1 1) : QuadraticAlgebra R 1 1 :=
  ⟨z.re + z.im, -z.im⟩
private def qNorm {R : Type*} [CommRing R] (z : QuadraticAlgebra R 1 1) : R :=
  z.re ^ 2 + z.re * z.im - z.im ^ 2
private lemma mul_qConj {R : Type*} [CommRing R] (z : QuadraticAlgebra R 1 1) :
    z * qConj z = ⟨qNorm z, 0⟩ :=
  QuadraticAlgebra.ext (by simp only [qConj, qNorm, QuadraticAlgebra.re_mul]; ring)
    (by simp only [qConj, QuadraticAlgebra.im_mul]; ring)

private abbrev Pair (q : ℕ) := ZMod q × ZMod q
private abbrev Mat2 (q : ℕ) := Pair q × Pair q × Pair q × Pair q
private def gadd {q : ℕ} (x y : Pair q) : Pair q := (x.1 + y.1, x.2 + y.2)
private def gneg {q : ℕ} (x : Pair q) : Pair q := (-x.1, -x.2)
private def gmul {q : ℕ} (x y : Pair q) : Pair q :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
private def mone (q : ℕ) : Mat2 q := ((1, 0), (0, 0), (0, 0), (1, 0))
private def mmul {q : ℕ} (M N : Mat2 q) : Mat2 q :=
  (gadd (gmul M.1 N.1) (gmul M.2.1 N.2.2.1), gadd (gmul M.1 N.2.1) (gmul M.2.1 N.2.2.2),
   gadd (gmul M.2.2.1 N.1) (gmul M.2.2.2 N.2.2.1), gadd (gmul M.2.2.1 N.2.1) (gmul M.2.2.2 N.2.2.2))
private def minv {q : ℕ} (M : Mat2 q) : Mat2 q := (M.2.2.2, gneg M.2.1, gneg M.2.2.1, M.1)
private def mpow {q : ℕ} (M : Mat2 q) : ℕ → Mat2 q
  | 0 => mone q | n + 1 => mmul (mpow M n) M
private def matKey {q : ℕ} (M : GoldenSLMod q) : Mat2 q :=
  (((M.1 0 0).re, (M.1 0 0).im), ((M.1 0 1).re, (M.1 0 1).im),
   ((M.1 1 0).re, (M.1 1 0).im), ((M.1 1 1).re, (M.1 1 1).im))
private lemma matKey_injective {q : ℕ} : Function.Injective (matKey (q := q)) := fun _ _ h ↦
  Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
    simp only [matKey, Prod.mk.injEq] at h
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> tauto
private lemma matKey_one (q : ℕ) : matKey (1 : GoldenSLMod q) = mone q := rfl
private lemma matKey_mul {q : ℕ} (M N : GoldenSLMod q) :
    matKey (M * N) = mmul (matKey M) (matKey N) := by
  simp [matKey, mmul, gadd, gmul, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matKey_inv {q : ℕ} (M : GoldenSLMod q) : matKey M⁻¹ = minv (matKey M) := by
  simp [matKey, minv, gneg, Matrix.adjugate_fin_two]
private lemma matKey_pow {q : ℕ} (M : GoldenSLMod q) (n : ℕ) :
    matKey (M ^ n) = mpow (matKey M) n := by
  induction n with | zero => rfl | succ n ih => rw [pow_succ, matKey_mul, ih]; rfl
private lemma matKey_redSL_matA (q : ℕ) :
    matKey (redSL q matA) = ((1, 0), (0, 1), (0, 0), (1, 0)) := by simp [matKey, redSL_apply_entry]
private lemma matKey_redSL_matB (q : ℕ) :
    matKey (redSL q matB) = ((1, 0), (0, 0), (0, 1), (1, 0)) := by simp [matKey, redSL_apply_entry]
private def evalWord (q : ℕ) : List Bool → GoldenSLMod q
  | [] => 1 | true :: w => redSL q matA * evalWord q w | false :: w => redSL q matB * evalWord q w
private def evalWordKey (q : ℕ) : List Bool → Mat2 q
  | [] => mone q
  | true :: w => mmul ((1, 0), (0, 1), (0, 0), (1, 0)) (evalWordKey q w)
  | false :: w => mmul ((1, 0), (0, 0), (0, 1), (1, 0)) (evalWordKey q w)
private lemma matKey_evalWord (q : ℕ) (w : List Bool) :
    matKey (evalWord q w) = evalWordKey q w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [evalWord, evalWordKey, matKey_mul, matKey_redSL_matA, matKey_redSL_matB, ih]
private lemma evalWord_mem_gammaMod (q : ℕ) (w : List Bool) : evalWord q w ∈ gammaMod q := by
  induction w with
  | nil => exact one_mem _
  | cons b w ih =>
    cases b
    · exact mul_mem ((mem_gammaMod_iff q _).mpr ⟨matB, matB_mem_heckeGroup, rfl⟩) ih
    · exact mul_mem ((mem_gammaMod_iff q _).mpr ⟨matA, matA_mem_heckeGroup, rfl⟩) ih
private lemma gammaMod_eq_closure (q : ℕ) :
    gammaMod q = Subgroup.closure ({redSL q matA, redSL q matB} : Set (GoldenSLMod q)) := by
  apply le_antisymm
  · intro g hg; obtain ⟨γ, hγ, rfl⟩ := (mem_gammaMod_iff q g).mp hg
    rw [heckeGroup_eq_closure_matA_matB] at hγ
    have hle : Subgroup.closure ({matA, matB} : Set GoldenSL) ≤ (Subgroup.closure
        ({redSL q matA, redSL q matB} : Set (GoldenSLMod q))).comap (redSL q) := by
      rw [Subgroup.closure_le]; rintro _ (rfl | rfl) <;> exact Subgroup.subset_closure (by simp)
    exact hle hγ
  · rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
    · exact (mem_gammaMod_iff q _).mpr ⟨matA, matA_mem_heckeGroup, rfl⟩
    · exact (mem_gammaMod_iff q _).mpr ⟨matB, matB_mem_heckeGroup, rfl⟩
private lemma subset_of_closure_two_left_mul {G : Type*} [Group G] {a b : G} {S : Set G}
    (h1 : (1 : G) ∈ S) (ha : ∀ x ∈ S, a * x ∈ S) (ha' : ∀ x ∈ S, a⁻¹ * x ∈ S)
    (hb : ∀ x ∈ S, b * x ∈ S) (hb' : ∀ x ∈ S, b⁻¹ * x ∈ S) :
    (Subgroup.closure ({a, b} : Set G) : Set G) ⊆ S := by
  let K : Subgroup G :=
    { carrier := {g | (∀ x ∈ S, g * x ∈ S) ∧ (∀ x ∈ S, g⁻¹ * x ∈ S)}
      one_mem' := ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
      mul_mem' := fun hg hh ↦ ⟨fun x hx ↦ by rw [mul_assoc]; exact hg.1 _ (hh.1 x hx),
        fun x hx ↦ by rw [mul_inv_rev, mul_assoc]; exact hh.2 _ (hg.2 x hx)⟩
      inv_mem' := fun hg ↦ ⟨hg.2, fun x hx ↦ by simpa using hg.1 x hx⟩ }
  have hle : Subgroup.closure ({a, b} : Set G) ≤ K := by
    rw [Subgroup.closure_le]; rintro _ (rfl | rfl) <;> [exact ⟨ha, ha'⟩; exact ⟨hb, hb'⟩]
  intro g hg; simpa using (hle hg).1 1 h1
private lemma card_goldenMod (q : ℕ) : Nat.card (GoldenMod q) = q * q := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd 1 1), Nat.card_prod, Nat.card_zmod]

private lemma card_goldenSLMod_prime (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ a b : ZMod p, a ≠ 0 ∨ b ≠ 0 → a ^ 2 + a * b - b ^ 2 ≠ 0) :
    Nat.card (GoldenSLMod p) = ((p * p) ^ 2 - 1) * (p * p) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  have : Finite (GoldenMod p) :=
    Finite.of_equiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd 1 1).symm
  let qInv : GoldenMod p → GoldenMod p := fun z ↦ ⟨(qNorm z)⁻¹, 0⟩ * qConj z
  have hinv : ∀ z : GoldenMod p, z ≠ 0 → z * qInv z = 1 := fun z hz ↦ by
    have hq : qNorm z ≠ 0 := hnorm z.re z.im (by
      by_contra h; push Not at h; exact hz (QuadraticAlgebra.ext h.1 h.2))
    rw [mul_left_comm, mul_qConj]; ext <;> simp [inv_mul_cancel₀ hq]
  have hne01 : ∀ M : GoldenSLMod p, (M.1 0 0, M.1 1 0) ≠ (0, 0) := fun M h0 ↦ by
    have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two, M.2]
    rw [show M.1 0 0 = 0 from congrArg Prod.fst h0, show M.1 1 0 = 0 from congrArg Prod.snd h0,
      zero_mul, mul_zero, sub_self] at hdet
    have := congrArg QuadraticAlgebra.re hdet; simp at this
  let e : GoldenSLMod p ≃ {v : GoldenMod p × GoldenMod p // v ≠ (0, 0)} × GoldenMod p :=
    { toFun := fun M ↦ (⟨(M.1 0 0, M.1 1 0), hne01 M⟩, if M.1 0 0 = 0 then M.1 1 1 else M.1 0 1)
      invFun := fun ⟨⟨(a, c), hne⟩, t⟩ ↦
        if ha : a = 0 then ⟨Matrix.of ![![0, -qInv c], ![c, t]], by
          simp [Matrix.det_fin_two, mul_comm (qInv c) c, hinv c (fun h ↦ hne (Prod.ext ha h))]⟩
        else ⟨Matrix.of ![![a, t], ![c, (1 + t * c) * qInv a]], by
          simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linear_combination (1 + t * c) * hinv a ha⟩
      left_inv := fun M ↦ by
        have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two, M.2]
        by_cases ha : M.1 0 0 = 0
        · have h01 : -qInv (M.1 1 0) = M.1 0 1 := by
            rw [ha, zero_mul, zero_sub] at hdet
            linear_combination qInv (M.1 1 0) * hdet +
              M.1 0 1 * hinv (M.1 1 0) (fun h ↦ hne01 M (Prod.ext ha h))
          exact Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [ha, h01]
        · have h11 : (1 + M.1 0 1 * M.1 1 0) * qInv (M.1 0 0) = M.1 1 1 := by
            linear_combination -qInv (M.1 0 0) * hdet + M.1 1 1 * hinv (M.1 0 0) ha
          exact Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [ha, h11]
      right_inv := fun ⟨⟨(a, _), _⟩, _⟩ ↦ by by_cases ha : a = 0 <;> simp [ha] }
  let eSub : Unit ⊕ {v : GoldenMod p × GoldenMod p // v ≠ (0, 0)} ≃ GoldenMod p × GoldenMod p :=
    { toFun := Sum.elim (fun _ ↦ (0, 0)) Subtype.val
      invFun := fun v ↦ if h : v = (0, 0) then Sum.inl () else Sum.inr ⟨v, h⟩
      left_inv := by rintro (⟨⟩ | ⟨v, hv⟩) <;> simp [*]
      right_inv := fun v ↦ by by_cases h : v = (0, 0) <;> simp [h] }
  have hsub : 1 + Nat.card {v : GoldenMod p × GoldenMod p // v ≠ (0, 0)} = (p * p) ^ 2 := by
    have h := Nat.card_congr eSub
    rw [Nat.card_sum, Nat.card_prod, Nat.card_unique, card_goldenMod p, ← sq] at h; exact h
  rw [Nat.card_congr e, Nat.card_prod, card_goldenMod p,
    show Nat.card {v : GoldenMod p × GoldenMod p // v ≠ (0, 0)} = (p * p) ^ 2 - 1 by omega]

/-- Exact cardinality `|SL₂(ℤ[φ]/(2))| = 60`. -/
theorem card_goldenSLMod_two : Nat.card (GoldenSLMod 2) = 60 := by
  rw [card_goldenSLMod_prime 2 Nat.prime_two (by decide)]; decide
/-- Exact cardinality `|SL₂(ℤ[φ]/(3))| = 720`. -/
theorem card_goldenSLMod_three : Nat.card (GoldenSLMod 3) = 720 := by
  rw [card_goldenSLMod_prime 3 Nat.prime_three (by decide)]; decide

private def r24Word (p : Fin 5 × Bool) : List Bool :=
  (List.replicate p.1.val [true, false]).flatten ++ if p.2 then [true] else []

/-- Exact cardinality `|Γ (mod 2)| = 10`. -/
theorem card_gammaMod_two : Nat.card (gammaMod 2) = 10 := by
  let f2 : Fin 5 × Bool → GoldenSLMod 2 := fun p ↦ evalWord 2 (r24Word p)
  have hinj : Function.Injective f2 := fun p₁ p₂ h ↦
    (by decide : ∀ p₁ p₂ : Fin 5 × Bool,
      evalWordKey 2 (r24Word p₁) = evalWordKey 2 (r24Word p₂) → p₁ = p₂) p₁ p₂
      (by rw [← matKey_evalWord, ← matKey_evalWord]; exact congrArg matKey h)
  have hcl : ∀ (g : GoldenSLMod 2) (gk : Mat2 2), matKey g = gk →
      (∀ p : Fin 5 × Bool, ∃ q, mmul gk (evalWordKey 2 (r24Word p)) = evalWordKey 2 (r24Word q)) →
      ∀ x ∈ Set.range f2, g * x ∈ Set.range f2 := by
    rintro g gk hgk hs _ ⟨p, rfl⟩; obtain ⟨q, hq⟩ := hs p
    exact ⟨q, (matKey_injective
      (by rw [matKey_mul, hgk, matKey_evalWord, matKey_evalWord, hq])).symm⟩
  have hclA := hcl (redSL 2 matA) ((1, 0), (0, 1), (0, 0), (1, 0)) (matKey_redSL_matA 2) (by decide)
  have hclB := hcl (redSL 2 matB) ((1, 0), (0, 0), (0, 1), (1, 0)) (matKey_redSL_matB 2) (by decide)
  have hAinv : (redSL 2 matA)⁻¹ = redSL 2 matA :=
    matKey_injective (by rw [matKey_inv, matKey_redSL_matA]; decide)
  have hBinv : (redSL 2 matB)⁻¹ = redSL 2 matB :=
    matKey_injective (by rw [matKey_inv, matKey_redSL_matB]; decide)
  have hsub : (gammaMod 2 : Set (GoldenSLMod 2)) ⊆ Set.range f2 := by
    rw [gammaMod_eq_closure 2]
    exact subset_of_closure_two_left_mul ⟨(0, false), rfl⟩
      hclA (hAinv.symm ▸ hclA) hclB (hBinv.symm ▸ hclB)
  let e : Fin 5 × Bool ≃ gammaMod 2 :=
    Equiv.ofBijective (fun p ↦ ⟨f2 p, evalWord_mem_gammaMod 2 _⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨g, hg⟩ ↦ by
        obtain ⟨p, hp⟩ := hsub hg; exact ⟨p, Subtype.ext hp⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private def lift2z (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 2
private def div2z (x : ZMod 4) : ZMod 2 := if x = 0 then 0 else 1
private def lift2 (z : GoldenMod 2) : GoldenMod 4 := ⟨lift2z z.re, lift2z z.im⟩
private lemma lift2_mul_lift2 (z w : GoldenMod 2) : lift2 z * lift2 w = 0 := by
  have h22 : ∀ x y : ZMod 2, lift2z x * lift2z y = 0 := by decide
  apply QuadraticAlgebra.ext <;>
    simp only [lift2, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero,
      QuadraticAlgebra.im_zero, one_mul, h22, add_zero]
private lemma lift2_add (z w : GoldenMod 2) : lift2 z + lift2 w = lift2 (z + w) := by
  have h2a : ∀ x y : ZMod 2, lift2z x + lift2z y = lift2z (x + y) := by decide
  apply QuadraticAlgebra.ext <;> simp [lift2, h2a]
private def mkK24 (a b c : GoldenMod 2) : GoldenSLMod 4 :=
  ⟨Matrix.of ![![1 + lift2 a, lift2 b], ![lift2 c, 1 + lift2 a]], by
    have h20 : lift2 a + lift2 a = 0 := by
      have h : ∀ x : ZMod 2, lift2z x + lift2z x = 0 := by decide
      apply QuadraticAlgebra.ext <;> simp [lift2, h]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_mul, mul_add, one_mul, mul_one, lift2_mul_lift2, sub_zero,
      add_zero]
    rw [add_assoc, h20, add_zero]⟩
private lemma mkK24_mul (a₁ b₁ c₁ a₂ b₂ c₂ : GoldenMod 2) :
    mkK24 a₁ b₁ c₁ * mkK24 a₂ b₂ c₂ = mkK24 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) :=
  Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, mkK24, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, add_mul, mul_add, one_mul, mul_one,
        lift2_mul_lift2, ← lift2_add]; ring)

/-- Exact cardinality `|SL₂(ℤ[φ]/(4))| = 3840`. -/
theorem card_goldenSLMod_four : Nat.card (GoldenSLMod 4) = 3840 := by
  let f : GoldenSLMod 4 →* GoldenSLMod 2 := redSLOfDvd (by decide : 2 ∣ 4)
  have hsurj : Function.Surjective f := fun g ↦ by
    obtain ⟨γ, rfl⟩ := redSL_surjective (by decide : 1 ≤ 2) g
    exact ⟨redSL 4 γ, DFunLike.congr_fun (redSLOfDvd_comp_redSL (by decide : 2 ∣ 4)) γ⟩
  have hred2 : ∀ x : ZMod 2, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (lift2z x) = 0 := by decide
  have hdiv_lift : ∀ x : ZMod 2, div2z (lift2z x) = x := by decide
  have hlift_div : ∀ x : ZMod 4,
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 0 → lift2z (div2z x) = x := by decide
  have hdiag : ∀ x y : ZMod 2, lift2z x + lift2z y = 0 → x = y := by decide
  let d2 : GoldenMod 4 → GoldenMod 2 := fun z ↦ ⟨div2z z.re, div2z z.im⟩
  let eK : GoldenMod 2 × GoldenMod 2 × GoldenMod 2 ≃ f.ker :=
    { toFun := fun ⟨a, b, c⟩ ↦ ⟨mkK24 a b c, Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
        rw [redSLOfDvd_apply_entry]
        fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
          simp [mkK24, lift2, redModOfDvd_re, redModOfDvd_im, hred2]⟩
      invFun := fun ⟨M, _⟩ ↦ (d2 (M.1 0 0 - 1), d2 (M.1 0 1), d2 (M.1 1 0))
      left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp [d2, mkK24, lift2, hdiv_lift]
      right_inv := fun ⟨M, hM⟩ ↦ by
        have hent : ∀ i j, redModOfDvd (by decide : 2 ∣ 4) (M.1 i j) =
            (1 : Matrix (Fin 2) (Fin 2) (GoldenMod 2)) i j := fun i j ↦
          congrFun (congrFun (congrArg Subtype.val hM) i) j
        have hlz : ∀ z : GoldenMod 4, redModOfDvd (by decide : 2 ∣ 4) z = 0 → lift2 (d2 z) = z :=
          fun z hz ↦ QuadraticAlgebra.ext (hlift_div z.re (congrArg QuadraticAlgebra.re hz))
            (hlift_div z.im (congrArg QuadraticAlgebra.im hz))
        have h00 : 1 + lift2 (d2 (M.1 0 0 - 1)) = M.1 0 0 := by
          rw [hlz _ (by rw [map_sub, map_one, hent 0 0]; simp), add_sub_cancel]
        have h01 : lift2 (d2 (M.1 0 1)) = M.1 0 1 := hlz _ (by simpa using hent 0 1)
        have h10 : lift2 (d2 (M.1 1 0)) = M.1 1 0 := hlz _ (by simpa using hent 1 0)
        have h11s : 1 + lift2 (d2 (M.1 1 1 - 1)) = M.1 1 1 := by
          rw [hlz _ (by rw [map_sub, map_one, hent 1 1]; simp), add_sub_cancel]
        have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two, M.2]
        rw [← h00, ← h01, ← h10, ← h11s] at hdet
        have hsum0 : lift2 (d2 (M.1 0 0 - 1)) + lift2 (d2 (M.1 1 1 - 1)) = 0 := by
          simp only [add_mul, mul_add, one_mul, mul_one, lift2_mul_lift2, add_zero,
            sub_zero] at hdet
          linear_combination hdet
        have heq11 : d2 (M.1 0 0 - 1) = d2 (M.1 1 1 - 1) := QuadraticAlgebra.ext
          (hdiag _ _ (congrArg QuadraticAlgebra.re hsum0))
          (hdiag _ _ (congrArg QuadraticAlgebra.im hsum0))
        refine Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_)
        fin_cases i <;> fin_cases j
        · exact h00
        · exact h01
        · exact h10
        · change 1 + lift2 (d2 (M.1 0 0 - 1)) = M.1 1 1; rw [heq11, h11s] }
  have hker : Nat.card f.ker = 64 := by
    rw [← Nat.card_congr eK, Nat.card_prod, Nat.card_prod, card_goldenMod 2]
  have hidx : f.ker.index = 60 := by
    change Nat.card (GoldenSLMod 4 ⧸ f.ker) = 60
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv,
      card_goldenSLMod_two]
  have hlag := Subgroup.index_mul_card f.ker; rw [hidx, hker] at hlag; exact hlag.symm

private abbrev Vec5 := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
private def mkH4 (v : Vec5) : GoldenSLMod 4 :=
  mkK24 ⟨v.1, v.2.1 + v.2.2.2.1⟩ ⟨v.2.1, v.2.2.1⟩ ⟨v.2.2.2.1, v.2.2.2.2⟩
private def mkH4Key (v : Vec5) : Mat2 4 :=
  ((1 + lift2z v.1, lift2z (v.2.1 + v.2.2.2.1)), (lift2z v.2.1, lift2z v.2.2.1),
   (lift2z v.2.2.2.1, lift2z v.2.2.2.2), (1 + lift2z v.1, lift2z (v.2.1 + v.2.2.2.1)))
private def extractH4Key (M : Mat2 4) : Vec5 :=
  (div2z (M.1.1 - 1), div2z M.2.1.1, div2z M.2.1.2, div2z M.2.2.1.1, div2z M.2.2.1.2)
private lemma matKey_mkH4 (v : Vec5) : matKey (mkH4 v) = mkH4Key v := by
  simp [matKey, mkH4, mkH4Key, mkK24, lift2]

/-- Exact cardinality `|Γ (mod 4)| = 320`. -/
theorem card_gammaMod_four : Nat.card (gammaMod 4) = 320 := by
  have hmkH4_add : ∀ v w : Vec5, mkH4 (v + w) = mkH4 v * mkH4 w := fun v w ↦ by
    rw [mkH4, mkH4, mkH4, mkK24_mul]; congr 1
    apply QuadraticAlgebra.ext <;> simp [add_assoc, add_left_comm]
  have hmkH4_mem : ∀ v : Vec5, mkH4 v ∈ gammaMod 4 := by
    let w1 := [false, true, false, true, true, false, true, false, true, true]
    let w2 := [false, false, false, true, false, false, true, false, true, true]
    let w4 := [false, false, true, false, true, true, false, true, true, true]
    have hgen : ∀ v : Vec5, mkH4Key v = mmul (mmul (mmul (mmul (mpow (evalWordKey 4 w1) v.1.val)
        (mpow (evalWordKey 4 w2) v.2.1.val)) (mpow (evalWordKey 4 [true, true]) v.2.2.1.val))
        (mpow (evalWordKey 4 w4) v.2.2.2.1.val))
        (mpow (evalWordKey 4 [false, false]) v.2.2.2.2.val) := by decide
    intro v
    have heq : mkH4 v = evalWord 4 w1 ^ v.1.val * evalWord 4 w2 ^ v.2.1.val *
        evalWord 4 [true, true] ^ v.2.2.1.val * evalWord 4 w4 ^ v.2.2.2.1.val *
        evalWord 4 [false, false] ^ v.2.2.2.2.val := matKey_injective (by
      simp only [matKey_mkH4, matKey_mul, matKey_pow, matKey_evalWord]; exact hgen v)
    rw [heq]; exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem (evalWord_mem_gammaMod 4 _) _)
      (pow_mem (evalWord_mem_gammaMod 4 _) _)) (pow_mem (evalWord_mem_gammaMod 4 _) _))
      (pow_mem (evalWord_mem_gammaMod 4 _) _)) (pow_mem (evalWord_mem_gammaMod 4 _) _)
  let f4 : Vec5 × (Fin 5 × Bool) → GoldenSLMod 4 := fun vp ↦ mkH4 vp.1 * evalWord 4 (r24Word vp.2)
  have hcl_gen : ∀ (g : GoldenSLMod 4) (gk : Mat2 4), matKey g = gk →
      (∀ v : Vec5, mmul gk (mkH4Key v) =
        mmul (mkH4Key (extractH4Key (mmul (mmul gk (mkH4Key v)) (minv gk)))) gk) →
      (∀ p : Fin 5 × Bool, ∃ q : Fin 5 × Bool, mmul gk (evalWordKey 4 (r24Word p)) =
        mmul (mkH4Key (extractH4Key (mmul (mmul gk (evalWordKey 4 (r24Word p)))
          (minv (evalWordKey 4 (r24Word q)))))) (evalWordKey 4 (r24Word q))) →
      ∀ x ∈ Set.range f4, g * x ∈ Set.range f4 := by
    rintro g gk hgk hc hs _ ⟨⟨v, p⟩, rfl⟩; obtain ⟨q, hq⟩ := hs p
    set u1 := extractH4Key (mmul (mmul gk (mkH4Key v)) (minv gk))
    set u2 := extractH4Key (mmul (mmul gk (evalWordKey 4 (r24Word p)))
      (minv (evalWordKey 4 (r24Word q))))
    have h1 : g * mkH4 v = mkH4 u1 * g :=
      matKey_injective (by rw [matKey_mul, matKey_mul, hgk, matKey_mkH4, matKey_mkH4]; exact hc v)
    have h2 : g * evalWord 4 (r24Word p) = mkH4 u2 * evalWord 4 (r24Word q) := matKey_injective (by
      rw [matKey_mul, matKey_mul, hgk, matKey_evalWord, matKey_mkH4, matKey_evalWord]; exact hq)
    exact ⟨(u1 + u2, q), by simp only [f4, hmkH4_add, mul_assoc, ← h2, ← mul_assoc g, h1]⟩
  have hclH : ∀ (w : Vec5) (x : GoldenSLMod 4), x ∈ Set.range f4 → mkH4 w * x ∈ Set.range f4 := by
    rintro w _ ⟨⟨v, p⟩, rfl⟩; exact ⟨(w + v, p), by simp [f4, hmkH4_add, mul_assoc]⟩
  have hclA := hcl_gen (redSL 4 matA) ((1, 0), (0, 1), (0, 0), (1, 0)) (matKey_redSL_matA 4)
    (by decide) (by decide)
  have hclB := hcl_gen (redSL 4 matB) ((1, 0), (0, 0), (0, 1), (1, 0)) (matKey_redSL_matB 4)
    (by decide) (by decide)
  have hAinv : (redSL 4 matA)⁻¹ = mkH4 (0, 0, 1, 0, 0) * redSL 4 matA :=
    matKey_injective (by rw [matKey_inv, matKey_mul, matKey_mkH4, matKey_redSL_matA]; decide)
  have hBinv : (redSL 4 matB)⁻¹ = mkH4 (0, 0, 0, 0, 1) * redSL 4 matB :=
    matKey_injective (by rw [matKey_inv, matKey_mul, matKey_mkH4, matKey_redSL_matB]; decide)
  have hsub : (gammaMod 4 : Set (GoldenSLMod 4)) ⊆ Set.range f4 := by
    rw [gammaMod_eq_closure 4]
    exact subset_of_closure_two_left_mul ⟨(0, (0, false)), matKey_injective (by
      simp only [f4, matKey_mul, matKey_mkH4, matKey_evalWord, matKey_one]; decide)⟩
      hclA (fun x hx ↦ by rw [hAinv, mul_assoc]; exact hclH _ _ (hclA x hx))
      hclB (fun x hx ↦ by rw [hBinv, mul_assoc]; exact hclH _ _ (hclB x hx))
  have hext : ∀ v : Vec5, extractH4Key (mkH4Key v) = v := by decide
  have hinj : Function.Injective f4 := by
    rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ heq
    have hmod2 : evalWord 2 (r24Word p₁) = evalWord 2 (r24Word p₂) := by
      have hmk1 : ∀ v, redSLOfDvd (by decide : 2 ∣ 4) (mkH4 v) = 1 := fun v ↦
        Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
          have hred : ∀ x : ZMod 2, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (lift2z x) = 0 := by
            decide
          rw [redSLOfDvd_apply_entry]
          fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
            simp [mkH4, mkK24, lift2, redModOfDvd_re, redModOfDvd_im, hred]
      have hw2 : ∀ w, redSLOfDvd (by decide : 2 ∣ 4) (evalWord 4 w) = evalWord 2 w := fun w ↦ by
        induction w with
        | nil => exact map_one _
        | cons b w ih =>
          have hA2 : redSLOfDvd (by decide : 2 ∣ 4) (redSL 4 matA) = redSL 2 matA :=
            DFunLike.congr_fun (redSLOfDvd_comp_redSL (by decide : 2 ∣ 4)) matA
          have hB2 : redSLOfDvd (by decide : 2 ∣ 4) (redSL 4 matB) = redSL 2 matB :=
            DFunLike.congr_fun (redSLOfDvd_comp_redSL (by decide : 2 ∣ 4)) matB
          cases b <;> simp [evalWord, map_mul, hA2, hB2, ih]
      simpa [f4, map_mul, hmk1, hw2] using congrArg (redSLOfDvd (by decide : 2 ∣ 4)) heq
    have hp : p₁ = p₂ := (by decide : ∀ p₁ p₂ : Fin 5 × Bool,
      evalWordKey 2 (r24Word p₁) = evalWordKey 2 (r24Word p₂) → p₁ = p₂) p₁ p₂
      (by rw [← matKey_evalWord, ← matKey_evalWord, hmod2])
    subst hp
    exact Prod.ext (by rw [← hext v₁, ← hext v₂, ← matKey_mkH4, ← matKey_mkH4,
      mul_right_cancel heq]) rfl
  let e : Vec5 × (Fin 5 × Bool) ≃ gammaMod 4 :=
    Equiv.ofBijective (fun vp ↦ ⟨f4 vp, mul_mem (hmkH4_mem vp.1) (evalWord_mem_gammaMod 4 _)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨g, hg⟩ ↦ by
        obtain ⟨vp, hvp⟩ := hsub hg; exact ⟨vp, Subtype.ext hvp⟩⟩
  rw [← Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin,
    Fintype.card_bool]

private def qInv3Key (x : Pair 3) : Pair 3 :=
  let n := x.1 * x.1 + x.1 * x.2 - x.2 * x.2; (n * (x.1 + x.2), -n * x.2)
private def proj3 (a c : Pair 3) : Option (Pair 3) :=
  if c = (0, 0) then none else some (gmul a (qInv3Key c))
private def rep3Word : Option (Pair 3) → List Bool
  | none => []
  | some (a, b) =>
    match a.val, b.val with
    | 0, 0 => [true, false, true, false] | 0, 1 => [false, true, true, false]
    | 0, 2 => [false, true, false]       | 1, 0 => [true, false, false]
    | 1, 1 => [true, true, false, false] | 1, 2 => [false, false]
    | 2, 0 => [true, true, false]        | 2, 1 => [false]
    | _, _ => [true, false]

/-- Exact cardinality `|Γ (mod 3)| = 120`. -/
theorem card_gammaMod_three : Nat.card (gammaMod 3) = 120 := by
  let D3w : List Bool := [true, false, true, true, false, false, true, false]
  let stab3 : Fin 4 × Fin 3 → GoldenSLMod 3 :=
    fun p ↦ evalWord 3 D3w ^ p.1.val * redSL 3 matA ^ p.2.val
  let stab3k : Fin 4 × Fin 3 → Mat2 3 :=
    fun p ↦ mmul (mpow (evalWordKey 3 D3w) p.1.val) (mpow ((1, 0), (0, 1), (0, 0), (1, 0)) p.2.val)
  have hstab3k : ∀ p, matKey (stab3 p) = stab3k p := fun p ↦ by
    simp [stab3, stab3k, matKey_mul, matKey_pow, matKey_evalWord, matKey_redSL_matA]
  have hstab_gen : ∀ (g : GoldenSLMod 3) (gk : Mat2 3), matKey g = gk →
      (∀ p : Fin 4 × Fin 3, ∃ r : Fin 4 × Fin 3, mmul gk (stab3k p) = stab3k r) →
      ∀ n p, ∃ r, g ^ n * stab3 p = stab3 r := fun g gk hgk hstep n ↦ by
    induction n with
    | zero => intro p; exact ⟨p, by simp⟩
    | succ n ih =>
      intro p; obtain ⟨r₁, hr₁⟩ := ih p; obtain ⟨r₂, hr₂⟩ := hstep r₁
      refine ⟨r₂, ?_⟩
      rw [pow_succ', mul_assoc, hr₁]
      exact matKey_injective (by rw [matKey_mul, hgk, hstab3k, hstab3k, hr₂])
  have hstabD := hstab_gen (evalWord 3 D3w) (evalWordKey 3 D3w) (matKey_evalWord 3 D3w) (by decide)
  have hstabA := hstab_gen (redSL 3 matA) ((1, 0), (0, 1), (0, 0), (1, 0)) (matKey_redSL_matA 3)
    (by decide)
  have hstab_mul : ∀ q p, ∃ r, stab3 q * stab3 p = stab3 r := fun q p ↦ by
    obtain ⟨r₁, hr₁⟩ := hstabA q.2.val p; obtain ⟨r₂, hr₂⟩ := hstabD q.1.val r₁
    exact ⟨r₂, by dsimp only [stab3]; rw [mul_assoc, hr₁, hr₂]⟩
  let f3 : Option (Pair 3) × (Fin 4 × Fin 3) → GoldenSLMod 3 :=
    fun xp ↦ evalWord 3 (rep3Word xp.1) * stab3 xp.2
  have hcl_gen : ∀ (g : GoldenSLMod 3) (gk : Mat2 3), matKey g = gk →
      (∀ x : Option (Pair 3), let M := mmul gk (evalWordKey 3 (rep3Word x)); ∃ q : Fin 4 × Fin 3,
        M = mmul (evalWordKey 3 (rep3Word (proj3 M.1 M.2.2.1))) (stab3k q)) →
      ∀ y ∈ Set.range f3, g * y ∈ Set.range f3 := by
    rintro g gk hgk hc _ ⟨⟨x, p⟩, rfl⟩
    obtain ⟨q, hq⟩ := hc x
    let x' := proj3 (mmul gk (evalWordKey 3 (rep3Word x))).1
      (mmul gk (evalWordKey 3 (rep3Word x))).2.2.1
    have hgrep : g * evalWord 3 (rep3Word x) = evalWord 3 (rep3Word x') * stab3 q := by
      apply matKey_injective
      rw [matKey_mul, matKey_mul, hgk, matKey_evalWord, matKey_evalWord, hstab3k]
      exact hq
    obtain ⟨r, hr⟩ := hstab_mul q p
    exact ⟨(x', r), show evalWord 3 (rep3Word x') * stab3 r =
        g * (evalWord 3 (rep3Word x) * stab3 p) by
      rw [← hr, ← mul_assoc, ← hgrep, mul_assoc]⟩
  have hclA := hcl_gen (redSL 3 matA) ((1, 0), (0, 1), (0, 0), (1, 0)) (matKey_redSL_matA 3)
    (by decide)
  have hclB := hcl_gen (redSL 3 matB) ((1, 0), (0, 0), (0, 1), (1, 0)) (matKey_redSL_matB 3)
    (by decide)
  have hAinv : (redSL 3 matA)⁻¹ = redSL 3 matA * redSL 3 matA :=
    matKey_injective (by rw [matKey_inv, matKey_mul, matKey_redSL_matA]; decide)
  have hBinv : (redSL 3 matB)⁻¹ = redSL 3 matB * redSL 3 matB :=
    matKey_injective (by rw [matKey_inv, matKey_mul, matKey_redSL_matB]; decide)
  have hsub : (gammaMod 3 : Set (GoldenSLMod 3)) ⊆ Set.range f3 := by
    rw [gammaMod_eq_closure 3]
    exact subset_of_closure_two_left_mul ⟨(none, (0, 0)), by simp [f3, rep3Word, evalWord, stab3]⟩
      hclA (fun y hy ↦ by rw [hAinv, mul_assoc]; exact hclA _ (hclA y hy))
      hclB (fun y hy ↦ by rw [hBinv, mul_assoc]; exact hclB _ (hclB y hy))
  have hact : ∀ (x : Option (Pair 3)) (p : Fin 4 × Fin 3),
      let M := mmul (evalWordKey 3 (rep3Word x)) (stab3k p); proj3 M.1 M.2.2.1 = x := by decide
  have hstab3_inj : Function.Injective stab3 := fun p₁ p₂ h ↦
    (by decide : ∀ p₁ p₂ : Fin 4 × Fin 3, stab3k p₁ = stab3k p₂ → p₁ = p₂) p₁ p₂
      (by rw [← hstab3k, ← hstab3k, h])
  have hA3_mem : redSL 3 matA ∈ gammaMod 3 :=
    (mem_gammaMod_iff 3 _).mpr ⟨matA, matA_mem_heckeGroup, rfl⟩
  let e : Option (Pair 3) × (Fin 4 × Fin 3) ≃ gammaMod 3 :=
    Equiv.ofBijective
      (fun xp ↦ ⟨f3 xp, mul_mem (evalWord_mem_gammaMod 3 _)
        (mul_mem (pow_mem (evalWord_mem_gammaMod 3 D3w) _) (pow_mem hA3_mem _))⟩)
      ⟨fun ⟨x₁, p₁⟩ ⟨x₂, p₂⟩ h ↦ by
        have hm := congrArg Subtype.val h
        have hx : x₁ = x₂ := by
          have h1 := congrArg (fun M ↦ proj3 (matKey M).1 (matKey M).2.2.1) hm
          simpa only [f3, matKey_mul, matKey_evalWord, hstab3k, hact] using h1
        subst hx; exact Prod.ext rfl (hstab3_inj (mul_left_cancel hm)),
      fun ⟨M, hM⟩ ↦ by obtain ⟨xp, hxp⟩ := hsub hM; exact ⟨xp, Subtype.ext hxp⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide

/-- Exact index `[SL₂(ℤ[φ]/(12)) : Γ (mod 12)] = 72`. -/
theorem index_gammaMod_twelve : (gammaMod 12).index = 72 := by
  have hlag := Subgroup.index_mul_card (gammaMod 12)
  have hG : Nat.card (GoldenSLMod 12) = 3840 * 720 := by
    rw [Nat.card_congr (goldenSLModCRT (by decide : Nat.Coprime 4 3)).toEquiv, Nat.card_prod,
      card_goldenSLMod_four, card_goldenSLMod_three]
  have hH : Nat.card (gammaMod 12) = 320 * 120 := by
    rw [Nat.card_congr gammaMod_twelve_crt.toEquiv, Nat.card_prod, card_gammaMod_four,
      card_gammaMod_three]
  rw [hG, hH] at hlag
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 320 * 120) hlag

/-! ### Section 3: Local admissibility characterization -/

private lemma redSL_eq_imp_comb_modEq {Q : ℕ} {γ M : GoldenSL} (h : redSL Q γ = redSL Q M) :
    combEll γ ≡ combEll M [ZMOD (Q : ℤ)] ∧ combCong γ ≡ combCong M [ZMOD (Q : ℤ)] := by
  have hre : ∀ i j, (γ.1 i j).re ≡ (M.1 i j).re [ZMOD (Q : ℤ)] := fun i j ↦
    (ZMod.intCast_eq_intCast_iff _ _ Q).mp
      (congrArg QuadraticAlgebra.re (congrFun (congrFun (congrArg Subtype.val h) i) j))
  have him : ∀ i j, (γ.1 i j).im ≡ (M.1 i j).im [ZMOD (Q : ℤ)] := fun i j ↦
    (ZMod.intCast_eq_intCast_iff _ _ Q).mp
      (congrArg QuadraticAlgebra.im (congrFun (congrFun (congrArg Subtype.val h) i) j))
  exact ⟨by simp only [combEll_def, orbitVec_zero, orbitVec_one]
            exact (((hre 0 1).add (him 0 1)).add (hre 1 1)).add (him 1 1),
         by simp only [combCong_def, orbitVec_zero, orbitVec_one]
            exact ((him 1 1).sub (him 0 1)).add (((hre 1 1).sub (hre 0 1)).mul_left 2)⟩

private lemma even_of_combPeriod_mod_two {n : ℤ} {γ : GoldenSL}
    (hmod : combPeriod γ ≡ n [ZMOD (2 : ℤ)]) : Even n := by
  obtain ⟨k, hk⟩ := even_combPeriod γ
  rcases (Int.ModEq.dvd_iff hmod).mp ⟨k, by rw [hk]; ring⟩ with ⟨m, rfl⟩
  exact ⟨m, by ring⟩

/-- Local admissibility using strictly asymmetric elements of `Γ⁺`: an integer `n` is realized
modulo every `q ≥ 1` by asymmetric billiard trajectories in `Γ⁺` iff `n` is even. -/
theorem asymmetric_admissible_iff_even (n : ℤ) :
    (∀ q : ℕ, 1 ≤ q → ∃ γ ∈ heckeSemigroup,
      IsAsymmetricElement γ ∧ combPeriod γ ≡ n [ZMOD (q : ℤ)]) ↔ Even n := by
  refine ⟨fun h ↦ by
    obtain ⟨γ, _, _, hmod⟩ := h 2 (by decide); exact even_of_combPeriod_mod_two hmod, ?_⟩
  rintro ⟨t, rfl⟩ q hq
  set Q : ℕ := 5 * q; have hQ : 1 ≤ Q := by omega
  set u : ℤ := 3 * (3 - t); set v : ℤ := t - 1 - 12 * u
  set M0 : GoldenSL := elemE12 ⟨12 * u, 0⟩; set M : GoldenSL := M0 * matA ^ v
  have hM0 : M0 ∈ principalCongruenceG 12 := (mem_principalCongruenceG_iff 12 M0).mpr
    (Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
      have h12 : (12 : ZMod 12) = 0 := rfl; rw [redSL_apply_entry]
      fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp [M0, h12])
  obtain ⟨γ0, hγ0, hγ0_eq⟩ :=
    gamma_lifting_gcd_twelve hQ M0 (principalCongruenceG_anti (Nat.gcd_dvd_right Q 12) hM0)
  have hmem_mod : redSL Q M ∈ gammaMod Q := (mem_gammaMod_iff Q _).mpr
    ⟨γ0 * matA ^ v, mul_mem ((mem_principalCongruenceGamma_iff _ γ0).mp hγ0).1
      (zpow_mem matA_mem_heckeGroup v), by rw [map_mul, hγ0_eq, ← map_mul]⟩
  have hmem_plus : redSL Q M ∈ gammaPlusMod Q :=
    (congrFun (congrArg Membership.mem (gammaPlusMod_eq_gammaMod hQ)) (redSL Q M)).mpr hmem_mod
  obtain ⟨γ, hγ, hγ_eq⟩ := (mem_gammaPlusMod_iff Q (redSL Q M)).mp hmem_plus
  obtain ⟨hell, hcong⟩ := redSL_eq_imp_comb_modEq hγ_eq
  have hM_eq : M = elemE12 ⟨12 * u, v⟩ := by
    rw [show M = elemE12 ⟨12 * u, 0⟩ * elemE12 ⟨0, v⟩ by rw [← matA_zpow], elemE12_mul]
    congr 1; ext <;> simp
  have hellM : combEll M = t := by
    simp only [combEll_def, orbitVec_zero, orbitVec_one, hM_eq, elemE12_coe, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]; dsimp only [v]; ring
  have hcongM : combCong M = 5 * (7 * (t - 3)) := by
    simp only [combCong_def, orbitVec_zero, orbitVec_one, hM_eq, elemE12_coe, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]; dsimp only [u, v]; ring
  have hasym : IsAsymmetricElement γ := by
    rw [isAsymmetricElement_iff]
    exact (Int.ModEq.dvd_iff (hcong.of_dvd (by exact_mod_cast dvd_mul_right 5 q))).mpr
      ⟨7 * (t - 3), hcongM⟩
  refine ⟨γ, hγ, hasym, ?_⟩
  rw [combPeriod_of_isAsymmetric hasym, show t + t = 2 * t by ring]
  exact (hellM ▸ hell.of_dvd (by exact_mod_cast dvd_mul_left q 5)).mul_left 2

/-- Local admissibility characterization: an integer `n` is locally admissible for combinatorial
billiard periods on the regular pentagon if and only if `n` is even. -/
theorem isAdmissible_iff_even (n : ℤ) : IsAdmissible n ↔ Even n :=
  ⟨fun h ↦ by obtain ⟨γ, _, hmod⟩ := h 2 (by decide); exact even_of_combPeriod_mod_two hmod,
   fun hn q hq ↦ by
     obtain ⟨γ, hγ, _, hmod⟩ := (asymmetric_admissible_iff_even n).mpr hn q hq
     exact ⟨γ, hγ, hmod⟩⟩

end Papers.arxiv_2409_10682
