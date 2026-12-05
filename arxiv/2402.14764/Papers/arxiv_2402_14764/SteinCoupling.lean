module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purevdorj Tuvaandorj, "A Combinatorial
   Central Limit Theorem for Stratified Randomization", arXiv:2402.14764,
   https://arxiv.org/abs/2402.14764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14764.StratifiedPermutation

/-!
# Finite-Sample Stein Coupling Bound for Stratified Permutations

Formalizes Appendix A (Step 2, Eqs. A.7–A.27) of Purevdorj Tuvaandorj's paper on the
combinatorial central limit theorem for stratified randomization:
* `coupledExpectation`, `steinCouplingA1`, `steinCouplingA2`, `steinCouplingA3`;
* `stein_coupling_identity_E_T_g`, `stein_coupling_A1_eq_zero`, `stein_coupling_A2_eq`, and
  `stein_coupling_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2402_14764

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Nat

/-! ### Finite-Sample Stein Coupling Bound -/

/-- The finite-sample coupled expectation over `(π, s, i₁, i₂, j₁, j₂)` used in Step 2 of
Appendix A (`p_s = n_s / N` and coupling weights `w_s(i₁, i₂, j₁, j₂)`). -/
noncomputable def coupledExpectation {S : ℕ} (n : Fin S → ℕ)
    (F : (s : Fin S) → Fin (n s) → Fin (n s) → Fin (n s) → Fin (n s) →
      StratifiedPerm n → ℝ) : ℝ :=
  let N : ℝ := ∑ s : Fin S, (n s : ℝ)
  (Fintype.card (StratifiedPerm n) : ℝ)⁻¹ *
    ∑ π : StratifiedPerm n, ∑ s : Fin S, ((n s : ℝ) / N) *
      ∑ i₁ : Fin (n s), ∑ i₂ : Fin (n s), ∑ j₁ : Fin (n s), ∑ j₂ : Fin (n s),
        couplingWeight i₁ i₂ j₁ j₂ * F s i₁ i₂ j₁ j₂ π

/-- The first Stein coupling remainder term `A₁` (Eq. A.8–A.9). -/
noncomputable def steinCouplingA1 {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (g : ℝ → ℝ) : ℝ :=
  coupledExpectation n fun s i₁ i₂ j₁ j₂ π ↦
    (∑ s' : Fin S, (n s' : ℝ)) * (Real.sqrt (stratifiedArrayVar a))⁻¹ *
      a s i₁ j₁ * g (stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π))

/-- The second Stein coupling term `A₂` (Eq. A.8, Substep 2). -/
noncomputable def steinCouplingA2 {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (g' : ℝ → ℝ) : ℝ :=
  coupledExpectation n fun s i₁ i₂ j₁ j₂ π ↦
    (∑ s' : Fin S, (n s' : ℝ)) * (Real.sqrt (stratifiedArrayVar a))⁻¹ * a s i₁ j₁ *
      (stratifiedPermStat a (bolthausenStar s i₁ i₂ j₁ j₂ π) -
        stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π)) * g' (stratifiedPermStat a π)

/-- The third Stein coupling remainder term `A₃` (Eq. A.8, Substep 3). -/
noncomputable def steinCouplingA3 {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (g g' : ℝ → ℝ) : ℝ :=
  coupledExpectation n fun s i₁ i₂ j₁ j₂ π ↦
    (∑ s' : Fin S, (n s' : ℝ)) * (Real.sqrt (stratifiedArrayVar a))⁻¹ * a s i₁ j₁ *
      (g (stratifiedPermStat a (bolthausenStar s i₁ i₂ j₁ j₂ π)) -
        g (stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π)) -
        (stratifiedPermStat a (bolthausenStar s i₁ i₂ j₁ j₂ π) -
          stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π)) * g' (stratifiedPermStat a π))

private def sum4 {m : ℕ} (f : Fin m → Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m, f i₁ i₂ j₁ j₂

private lemma sum4_congr {m : ℕ} {f g : Fin m → Fin m → Fin m → Fin m → ℝ}
    (h : ∀ i₁ i₂ j₁ j₂, f i₁ i₂ j₁ j₂ = g i₁ i₂ j₁ j₂) : sum4 f = sum4 g :=
  Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ h i₁ i₂ j₁ j₂

private lemma sum4_add {m : ℕ} (f g : Fin m → Fin m → Fin m → Fin m → ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ f i₁ i₂ j₁ j₂ + g i₁ i₂ j₁ j₂) = sum4 f + sum4 g := by
  simp only [sum4, Finset.sum_add_distrib]

private lemma sum4_mul_left {m : ℕ} (c : ℝ) (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ c * f i₁ i₂ j₁ j₂) = c * sum4 f := by
  simp only [sum4, Finset.mul_sum]

private lemma sum4_mul_right {m : ℕ} (f : Fin m → Fin m → Fin m → Fin m → ℝ) (c : ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ f i₁ i₂ j₁ j₂ * c) = sum4 f * c := by
  simp only [sum4, Finset.sum_mul]

private lemma sum4_le_sum4 {m : ℕ} {f g : Fin m → Fin m → Fin m → Fin m → ℝ}
    (h : ∀ i₁ i₂ j₁ j₂, f i₁ i₂ j₁ j₂ ≤ g i₁ i₂ j₁ j₂) : sum4 f ≤ sum4 g :=
  Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
    Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ h i₁ i₂ j₁ j₂

private lemma abs_sum4_le {m : ℕ} (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    |sum4 f| ≤ sum4 (fun i₁ i₂ j₁ j₂ ↦ |f i₁ i₂ j₁ j₂|) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _

private lemma sum4_comm_outer {m : ℕ} {α : Type*} [Fintype α]
    (f : α → Fin m → Fin m → Fin m → Fin m → ℝ) :
    (∑ x : α, sum4 (f x)) = sum4 (fun i₁ i₂ j₁ j₂ ↦ ∑ x : α, f x i₁ i₂ j₁ j₂) := by
  simp only [sum4]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private def permDaggerStep {m : ℕ} (i₁ i₂ j₁ j₂ : Fin m) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) := σ * bolthausenTau i₁ i₂ (σ.symm j₁) (σ.symm j₂)

private abbrev OtherPerms {S : ℕ} (n : Fin S → ℕ) (s : Fin S) :=
  (s' : {s' : Fin S // s' ≠ s}) → Equiv.Perm (Fin (n s'.1))

private noncomputable def splitPerm {S : ℕ} (n : Fin S → ℕ) (s : Fin S)
    (σ : Equiv.Perm (Fin (n s))) (π' : OtherPerms n s) : StratifiedPerm n :=
  (Equiv.piSplitAt s (fun s' ↦ Equiv.Perm (Fin (n s')))).symm (σ, π')

private lemma sum_stratifiedPerm_split {S : ℕ} (n : Fin S → ℕ) (s : Fin S)
    (Φ : StratifiedPerm n → ℝ) :
    ∑ π : StratifiedPerm n, Φ π =
      ∑ σ : Equiv.Perm (Fin (n s)), ∑ π' : OtherPerms n s, Φ (splitPerm n s σ π') := by
  let e := Equiv.piSplitAt s (fun s' ↦ Equiv.Perm (Fin (n s')))
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]; rfl

private lemma piSplitAt_symm_dagger {S : ℕ} (n : Fin S → ℕ) (s : Fin S)
    (i₁ i₂ j₁ j₂ : Fin (n s)) (σ : Equiv.Perm (Fin (n s))) (π' : OtherPerms n s) :
    bolthausenDagger s i₁ i₂ j₁ j₂ (splitPerm n s σ π') =
      splitPerm n s (permDaggerStep i₁ i₂ j₁ j₂ σ) π' := by
  ext s' x; by_cases hs : s' = s
  · subst hs; simp [splitPerm, permDaggerStep]
  · simp [splitPerm, hs, Equiv.piSplitAt]

private lemma piSplitAt_symm_star {S : ℕ} (n : Fin S → ℕ) (s : Fin S)
    (i₁ i₂ j₁ j₂ : Fin (n s)) (σ : Equiv.Perm (Fin (n s))) (π' : OtherPerms n s) :
    bolthausenStar s i₁ i₂ j₁ j₂ (splitPerm n s σ π') =
      splitPerm n s (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂) π' := by
  ext s' x; by_cases hs : s' = s
  · subst hs; simp [splitPerm, permDaggerStep]
  · simp [splitPerm, hs, Equiv.piSplitAt]

private lemma totalSampleSize_pos {S : ℕ} {n : Fin S → ℕ} (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s) :
    0 < ∑ s : Fin S, (n s : ℝ) := by
  have h2S : (2 * S : ℕ) ≤ ∑ s : Fin S, n s := two_mul_le_sum_of_two_le hn
  have hpos : (0 : ℝ) < ((∑ s : Fin S, n s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ∑ s, n s)
  simpa [Nat.cast_sum] using hpos

private lemma sum4_congr_ring {m : ℕ} {f g : Fin m → Fin m → Fin m → Fin m → ℝ}
    (h : ∀ i₁ i₂ j₁ j₂, f i₁ i₂ j₁ j₂ = g i₁ i₂ j₁ j₂) :
    (∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m, f i₁ i₂ j₁ j₂) =
      ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m, g i₁ i₂ j₁ j₂ :=
  sum4_congr h

private lemma sum_couplingWeight_bolthausenStar_fst {m : ℕ} (hm : 2 ≤ m) (i₁ : Fin m)
    (F : Equiv.Perm (Fin m) → ℝ) :
    (∑ i₂ : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
      couplingWeight i₁ i₂ j₁ j₂ *
        ∑ σ : Equiv.Perm (Fin m), F (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) =
    (m : ℝ)⁻¹ * ∑ ρ : Equiv.Perm (Fin m), F ρ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
  have hdiag :
      (∑ j₁ : Fin m, ∑ j₂ : Fin m, couplingWeight i₁ i₁ j₁ j₂ *
        ∑ σ : Equiv.Perm (Fin m), F (permDaggerStep i₁ i₁ j₁ j₂ σ * Equiv.swap i₁ i₁)) =
      (m : ℝ)⁻¹ ^ 2 * ∑ ρ : Equiv.Perm (Fin m), F ρ := by
    have hj1 : ∀ j₁ : Fin m,
        (∑ j₂ : Fin m, couplingWeight i₁ i₁ j₁ j₂ *
          ∑ σ : Equiv.Perm (Fin m), F (permDaggerStep i₁ i₁ j₁ j₂ σ * Equiv.swap i₁ i₁)) =
        (m : ℝ)⁻¹ ^ 3 * ∑ σ : Equiv.Perm (Fin m), F (σ * Equiv.swap i₁ (σ.symm j₁)) := by
      intro j₁; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      have h0 : (∑ j₂ ∈ Finset.univ.erase j₁, couplingWeight i₁ i₁ j₁ j₂ *
          ∑ σ : Equiv.Perm (Fin m), F (permDaggerStep i₁ i₁ j₁ j₂ σ * Equiv.swap i₁ i₁)) = 0 :=
        Finset.sum_eq_zero fun j₂ hj₂ ↦ by simp [(Finset.ne_of_mem_erase hj₂).symm]
      rw [h0, add_zero, couplingWeight_diag]; congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg F ?_
      simp [permDaggerStep]; rfl
    simp_rw [hj1, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner_σ : ∀ σ : Equiv.Perm (Fin m),
        (∑ j₁ : Fin m, F (σ * Equiv.swap i₁ (σ.symm j₁))) =
        ∑ k : Fin m, F (σ * Equiv.swap i₁ k) := fun σ ↦
      Equiv.sum_comp σ.symm (fun k ↦ F (σ * Equiv.swap i₁ k))
    simp_rw [hinner_σ]; rw [Finset.sum_comm]
    have hinner_k : ∀ k : Fin m,
        (∑ σ : Equiv.Perm (Fin m), F (σ * Equiv.swap i₁ k)) =
        ∑ ρ : Equiv.Perm (Fin m), F ρ := fun k ↦
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap i₁ k)) F
    simp_rw [hinner_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hoff :
      (∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        couplingWeight i₁ i₂ j₁ j₂ *
          ∑ σ : Equiv.Perm (Fin m), F (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) =
      ((m : ℝ) - 1) * (m : ℝ)⁻¹ ^ 2 * ∑ ρ : Equiv.Perm (Fin m), F ρ := by
    have hterm : ∀ i₂ ∈ Finset.univ.erase i₁,
        (∑ j₁ : Fin m, ∑ j₂ : Fin m, couplingWeight i₁ i₂ j₁ j₂ *
          ∑ σ : Equiv.Perm (Fin m), F (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) =
        (m : ℝ)⁻¹ ^ 2 * ∑ ρ : Equiv.Perm (Fin m), F ρ := by
      intro i₂ hi₂; have hi : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂).symm
      have hsplit : ∀ j₁ : Fin m,
          (∑ j₂ : Fin m, couplingWeight i₁ i₂ j₁ j₂ *
            ∑ σ : Equiv.Perm (Fin m), F (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) =
          (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹ *
            ∑ j₂ ∈ Finset.univ.erase j₁, ∑ σ : Equiv.Perm (Fin m),
              F (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂) := by
        intro j₁; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        have hw0 : couplingWeight i₁ i₂ j₁ j₁ = 0 := by simp [hi]
        rw [hw0, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
        rw [couplingWeight_offDiag hi (Finset.ne_of_mem_erase hj₂).symm]
      simp_rw [hsplit, ← Finset.mul_sum]
      have hbij :
          (∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, ∑ σ : Equiv.Perm (Fin m),
            F (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) =
          ∑ ρ : Equiv.Perm (Fin m), ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, F ρ := by
        have hlhs_sig :
            (∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, ∑ σ : Equiv.Perm (Fin m),
              F (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) =
            ∑ x ∈ Finset.univ.sigma (fun j₁ : Fin m ↦
              (Finset.univ.erase j₁).sigma fun _ : Fin m ↦
                (Finset.univ : Finset (Equiv.Perm (Fin m)))),
              F (permDaggerStep i₁ i₂ x.1 x.2.1 x.2.2 * Equiv.swap i₁ i₂) := by
          simp only [Finset.sum_sigma']
        have hrhs_sig :
            (∑ ρ : Equiv.Perm (Fin m), ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, F ρ) =
            ∑ y ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).sigma
              (fun _ ↦ Finset.univ.sigma fun a : Fin m ↦ Finset.univ.erase a), F y.1 := by
          simp only [Finset.sum_sigma']
        rw [hlhs_sig, hrhs_sig]
        refine Finset.sum_bij
          (fun x _ ↦ ⟨permDaggerStep i₁ i₂ x.1 x.2.1 x.2.2 * Equiv.swap i₁ i₂,
            ⟨x.2.2.symm x.1, x.2.2.symm x.2.1⟩⟩)
          (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, and_true,
            true_and] at hx ⊢
          exact fun h ↦ hx (x.2.2.symm.injective h)
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, and_true,
            true_and] at hx₁ hx₂
          have hρ : permDaggerStep i₁ i₂ x₁.1 x₁.2.1 x₁.2.2 * Equiv.swap i₁ i₂ =
              permDaggerStep i₁ i₂ x₂.1 x₂.2.1 x₂.2.2 * Equiv.swap i₁ i₂ :=
            congrArg (fun z : (_ : Equiv.Perm (Fin m)) × (_ : Fin m) × Fin m ↦ z.1) heq
          have ha : x₁.2.2.symm x₁.1 = x₂.2.2.symm x₂.1 :=
            congrArg (fun z : (_ : Equiv.Perm (Fin m)) × (_ : Fin m) × Fin m ↦ z.2.1) heq
          have hb : x₁.2.2.symm x₁.2.1 = x₂.2.2.symm x₂.2.1 :=
            congrArg (fun z : (_ : Equiv.Perm (Fin m)) × (_ : Fin m) × Fin m ↦ z.2.2) heq
          have hiff1 : i₁ = i₂ ↔ x₁.2.2.symm x₁.1 = x₁.2.2.symm x₁.2.1 :=
            ⟨fun h ↦ absurd h hi, fun h ↦ absurd (x₁.2.2.symm.injective h).symm hx₁⟩
          have hiff2 : i₁ = i₂ ↔ x₂.2.2.symm x₂.1 = x₂.2.2.symm x₂.2.1 :=
            ⟨fun h ↦ absurd h hi, fun h ↦ absurd (x₂.2.2.symm.injective h).symm hx₂⟩
          have hj1 : x₁.1 = x₂.1 := by
            have e1 : (permDaggerStep i₁ i₂ x₁.1 x₁.2.1 x₁.2.2 * Equiv.swap i₁ i₂) i₁ = x₁.1 := by
              simp [permDaggerStep, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                bolthausenTau_apply_snd hiff1]
            have e2 : (permDaggerStep i₁ i₂ x₂.1 x₂.2.1 x₂.2.2 * Equiv.swap i₁ i₂) i₁ = x₂.1 := by
              simp [permDaggerStep, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                bolthausenTau_apply_snd hiff2]
            rw [← e1, ← e2, hρ]
          have hj2 : x₁.2.1 = x₂.2.1 := by
            have e1 : (permDaggerStep i₁ i₂ x₁.1 x₁.2.1 x₁.2.2 * Equiv.swap i₁ i₂) i₂ = x₁.2.1 := by
              simp [permDaggerStep, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                bolthausenTau_apply_fst hiff1]
            have e2 : (permDaggerStep i₁ i₂ x₂.1 x₂.2.1 x₂.2.2 * Equiv.swap i₁ i₂) i₂ = x₂.2.1 := by
              simp [permDaggerStep, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                bolthausenTau_apply_fst hiff2]
            rw [← e1, ← e2, hρ]
          have hσ : x₁.2.2 = x₂.2.2 := by
            have hτ : bolthausenTau i₁ i₂ (x₁.2.2.symm x₁.1) (x₁.2.2.symm x₁.2.1) =
                bolthausenTau i₁ i₂ (x₂.2.2.symm x₂.1) (x₂.2.2.symm x₂.2.1) := by rw [ha, hb]
            have hmul_eq : x₁.2.2 * bolthausenTau i₁ i₂ (x₁.2.2.symm x₁.1) (x₁.2.2.symm x₁.2.1) =
                x₂.2.2 * bolthausenTau i₁ i₂ (x₂.2.2.symm x₂.1) (x₂.2.2.symm x₂.2.1) :=
              mul_right_cancel (b := Equiv.swap i₁ i₂) hρ
            rw [hτ] at hmul_eq; exact mul_right_cancel hmul_eq
          rcases x₁ with ⟨a1, b1, c1⟩; rcases x₂ with ⟨a2, b2, c2⟩
          simp only at hj1 hj2 hσ; subst hj1 hj2 hσ; rfl
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, and_true, true_and] at hy
          let ρ := y.1; let a := y.2.1; let b := y.2.2
          let σ := ρ * Equiv.swap i₁ i₂ * (bolthausenTau i₁ i₂ a b).symm
          have hiff : i₁ = i₂ ↔ a = b := ⟨fun h ↦ absurd h hi, fun h ↦ absurd h.symm hy⟩
          have htau_a : (bolthausenTau i₁ i₂ a b).symm a = i₂ :=
            (bolthausenTau i₁ i₂ a b).symm_apply_eq.mpr (bolthausenTau_apply_snd hiff).symm
          have htau_b : (bolthausenTau i₁ i₂ a b).symm b = i₁ :=
            (bolthausenTau i₁ i₂ a b).symm_apply_eq.mpr (bolthausenTau_apply_fst hiff).symm
          have ha_eq : σ.symm (ρ i₁) = a := by
            rw [Equiv.symm_apply_eq]
            simp only [σ, Equiv.Perm.mul_apply, htau_a, Equiv.swap_apply_right]
          have hb_eq : σ.symm (ρ i₂) = b := by
            rw [Equiv.symm_apply_eq]
            simp only [σ, Equiv.Perm.mul_apply, htau_b, Equiv.swap_apply_left]
          refine ⟨⟨ρ i₁, ρ i₂, σ⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, and_true, true_and]
            exact fun h ↦ hi (ρ.injective (Eq.symm h))
          · have hρ_eq : permDaggerStep i₁ i₂ (ρ i₁) (ρ i₂) σ * Equiv.swap i₁ i₂ = ρ := by
              dsimp only [permDaggerStep]; rw [ha_eq, hb_eq]; dsimp only [σ]
              have hinv : (bolthausenTau i₁ i₂ a b).symm * bolthausenTau i₁ i₂ a b = 1 := by
                ext z; simp
              calc ρ * Equiv.swap i₁ i₂ * (bolthausenTau i₁ i₂ a b).symm *
                      bolthausenTau i₁ i₂ a b * Equiv.swap i₁ i₂
                  = ρ * Equiv.swap i₁ i₂ *
                      ((bolthausenTau i₁ i₂ a b).symm * bolthausenTau i₁ i₂ a b) *
                      Equiv.swap i₁ i₂ := by simp only [mul_assoc]
                _ = ρ * (Equiv.swap i₁ i₂ * Equiv.swap i₁ i₂) := by rw [hinv, mul_one, mul_assoc]
                _ = ρ := by rw [Equiv.swap_mul_self, mul_one]
            rcases y with ⟨y1, y2, y3⟩; dsimp only [ρ, a, b] at hρ_eq ha_eq hb_eq
            rw [hρ_eq, ha_eq, hb_eq]
      rw [hbij]
      have hconst : (∑ ρ : Equiv.Perm (Fin m), ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, F ρ) =
          (m : ℝ) * ((m : ℝ) - 1) * ∑ ρ : Equiv.Perm (Fin m), F ρ := by
        have hinner : ∀ ρ : Equiv.Perm (Fin m),
            (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, F ρ) = (m : ℝ) * ((m : ℝ) - 1) * F ρ :=
          fun ρ ↦ by
            simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, hm1_cast]; ring
        simp_rw [hinner, ← Finset.mul_sum]
      rw [hconst]; field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hm1_cast]; ring
  rw [hdiag, hoff]; field_simp; ring

/-- Stein coupling identity for `E[T^π g(T^π)]` (Appendix A Step 2, Eq. A.7). -/
theorem stein_coupling_identity_E_T_g {S : ℕ} {n : Fin S → ℕ}
    (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s)
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (g : ℝ → ℝ) :
    ∫ π, stratifiedPermStat a π * g (stratifiedPermStat a π)
      ∂(uniformStratifiedPermMeasure n) =
    coupledExpectation n fun s i₁ i₂ j₁ j₂ π ↦
      (∑ s' : Fin S, (n s' : ℝ)) * (Real.sqrt (stratifiedArrayVar a))⁻¹ *
        a s i₁ j₁ * g (stratifiedPermStat a (bolthausenStar s i₁ i₂ j₁ j₂ π)) := by
  have hN_ne : (∑ s : Fin S, (n s : ℝ)) ≠ 0 := ne_of_gt (totalSampleSize_pos hS hn)
  rw [integral_uniformStratifiedPermMeasure]; simp only [coupledExpectation]; congr 1
  rw [Finset.sum_comm]; simp only [stratifiedPermStat_def, div_eq_inv_mul]
  set σinv : ℝ := (Real.sqrt (stratifiedArrayVar a))⁻¹
  have hlhs : (∑ π : StratifiedPerm n,
      (σinv * ∑ s : Fin S, ∑ i : Fin (n s), a s i (π s i)) *
        g (σinv * ∑ s' : Fin S, ∑ i : Fin (n s'), a s' i (π s' i))) =
      ∑ s : Fin S, ∑ π : StratifiedPerm n,
        (σinv * ∑ i : Fin (n s), a s i (π s i)) *
          g (σinv * ∑ s' : Fin S, ∑ i : Fin (n s'), a s' i (π s' i)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_comm
  rw [hlhs]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfactor : ∀ π : StratifiedPerm n,
      ((n s : ℝ) / ∑ s' : Fin S, (n s' : ℝ)) *
        (sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
          ((∑ s' : Fin S, (n s' : ℝ)) * σinv * a s i₁ j₁ *
            g (σinv * ∑ s', ∑ i, a s' i (bolthausenStar s i₁ i₂ j₁ j₂ π s' i)))) =
      (n s : ℝ) * σinv *
        sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
          (a s i₁ j₁ * g (σinv * ∑ s', ∑ i, a s' i (bolthausenStar s i₁ i₂ j₁ j₂ π s' i))) :=
    fun _ ↦ by simp only [sum4, Finset.mul_sum]; exact sum4_congr_ring fun _ _ _ _ ↦ by field_simp
  simp only [div_eq_inv_mul, sum4] at hfactor; simp_rw [hfactor]
  conv_rhs => rw [sum_stratifiedPerm_split n s]
  simp_rw [piSplitAt_symm_star]
  let G := fun (π' : OtherPerms n s) (ρ : Equiv.Perm (Fin (n s))) ↦
    g (σinv * ∑ s', ∑ i, a s' i (splitPerm n s ρ π' s' i))
  have hreplace : ∀ (σ : Equiv.Perm (Fin (n s))) (π' : OtherPerms n s) (i₁ i₂ j₁ j₂ : Fin (n s)),
      couplingWeight i₁ i₂ j₁ j₂ *
        (a s i₁ j₁ * G π' (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) =
      couplingWeight i₁ i₂ j₁ j₂ *
        (a s i₁ ((permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂) i₁) *
          G π' (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) := by
    intro σ π' i₁ i₂ j₁ j₂; by_cases hiff : i₁ = i₂ ↔ j₁ = j₂
    · have hj1 : (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂) i₁ = j₁ := by
        simpa [piSplitAt_symm_star, splitPerm, permDaggerStep] using
          bolthausenStar_apply_fst (n := n) (s := s) hiff (splitPerm n s σ π')
      rw [hj1]
    · simp [couplingWeight_eq_zero_of_not_iff hiff]
  change _ = ∑ σ, ∑ π', (n s : ℝ) * σinv * sum4 fun i₁ i₂ j₁ j₂ ↦
    couplingWeight i₁ i₂ j₁ j₂ *
      (a s i₁ j₁ * G π' (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂))
  simp_rw [hreplace]; rw [Finset.sum_comm]
  have hswap_inner : ∀ π' : OtherPerms n s,
      (∑ σ : Equiv.Perm (Fin (n s)), sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
        (a s i₁ ((permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂) i₁) *
          G π' (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂))) =
      sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * ∑ σ : Equiv.Perm (Fin (n s)),
        (a s i₁ ((permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂) i₁) *
          G π' (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) := fun _ ↦ by
    rw [sum4_comm_outer]; exact sum4_congr fun _ _ _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hstar_apply : ∀ π' : OtherPerms n s,
      (sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * ∑ σ : Equiv.Perm (Fin (n s)),
        (a s i₁ ((permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂) i₁) *
          G π' (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂))) =
      (n s : ℝ)⁻¹ * ∑ i₁ : Fin (n s), ∑ ρ : Equiv.Perm (Fin (n s)), a s i₁ (ρ i₁) * G π' ρ := by
    intro π'; simp only [sum4]
    have h1 : (∑ i₁ : Fin (n s), ∑ i₂ : Fin (n s), ∑ j₁ : Fin (n s), ∑ j₂ : Fin (n s),
        couplingWeight i₁ i₂ j₁ j₂ * ∑ σ : Equiv.Perm (Fin (n s)),
          (a s i₁ ((permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂) i₁) *
            G π' (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂))) =
        ∑ i₁ : Fin (n s), (n s : ℝ)⁻¹ * ∑ ρ : Equiv.Perm (Fin (n s)), a s i₁ (ρ i₁) * G π' ρ :=
      Finset.sum_congr rfl fun i₁ _ ↦
        sum_couplingWeight_bolthausenStar_fst (hn s) i₁ (fun ρ ↦ a s i₁ (ρ i₁) * G π' ρ)
    rw [h1, ← Finset.mul_sum]
  simp_rw [← Finset.mul_sum, hswap_inner, hstar_apply]; rw [sum_stratifiedPerm_split n s]
  have hns_ne : (n s : ℝ) ≠ 0 := by have : 2 ≤ n s := hn s; exact_mod_cast (by omega : n s ≠ 0)
  simp only [← mul_assoc, ← Finset.mul_sum]; dsimp only [G]
  have hreord : (∑ π' : OtherPerms n s, ∑ i₁ : Fin (n s), ∑ σ : Equiv.Perm (Fin (n s)),
      a s i₁ (σ i₁) * g (σinv * ∑ s', ∑ i, a s' i (splitPerm n s σ π' s' i))) =
      ∑ σ : Equiv.Perm (Fin (n s)), ∑ π' : OtherPerms n s,
        (∑ i₁ : Fin (n s), a s i₁ (σ i₁)) *
          g (σinv * ∑ s', ∑ i, a s' i (splitPerm n s σ π' s' i)) := by
    calc (∑ π' : OtherPerms n s, ∑ i₁ : Fin (n s), ∑ σ : Equiv.Perm (Fin (n s)),
          a s i₁ (σ i₁) * g (σinv * ∑ s', ∑ i, a s' i (splitPerm n s σ π' s' i)))
        = ∑ π' : OtherPerms n s, ∑ σ : Equiv.Perm (Fin (n s)), ∑ i₁ : Fin (n s),
            a s i₁ (σ i₁) * g (σinv * ∑ s', ∑ i, a s' i (splitPerm n s σ π' s' i)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin (n s)), ∑ π' : OtherPerms n s, ∑ i₁ : Fin (n s),
            a s i₁ (σ i₁) * g (σinv * ∑ s', ∑ i, a s' i (splitPerm n s σ π' s' i)) :=
          Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin (n s)), ∑ π' : OtherPerms n s,
            (∑ i₁ : Fin (n s), a s i₁ (σ i₁)) *
              g (σinv * ∑ s', ∑ i, a s' i (splitPerm n s σ π' s' i)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hsplit_s : ∀ (σ : Equiv.Perm (Fin (n s))) (π' : OtherPerms n s),
      splitPerm n s σ π' s = σ := fun σ π' ↦ by simp [splitPerm]
  rw [hreord]; simp_rw [hsplit_s]; field_simp
  simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Substep 1 (Eq. A.9): `A₁ = 0` for any doubly centered array `a`. -/
theorem stein_coupling_A1_eq_zero {S : ℕ} {n : Fin S → ℕ}
    (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s)
    {a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ}
    (hcent : IsCenteredStratifiedArray a) (g : ℝ → ℝ) :
    steinCouplingA1 a g = 0 := by
  have hN_ne : (∑ s : Fin S, (n s : ℝ)) ≠ 0 := ne_of_gt (totalSampleSize_pos hS hn)
  simp only [steinCouplingA1, coupledExpectation]
  rw [Finset.sum_comm, Finset.sum_eq_zero, mul_zero]; intro s _
  have hfactor : ∀ π : StratifiedPerm n,
      ((n s : ℝ) / ∑ s' : Fin S, (n s' : ℝ)) *
        (sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
          ((∑ s' : Fin S, (n s' : ℝ)) * (Real.sqrt (stratifiedArrayVar a))⁻¹ *
            a s i₁ j₁ * g (stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π)))) =
      (n s : ℝ) * (Real.sqrt (stratifiedArrayVar a))⁻¹ *
        sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
          (a s i₁ j₁ * g (stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π))) := fun _ ↦ by
    simp only [sum4, Finset.mul_sum]; exact sum4_congr_ring fun _ _ _ _ ↦ by field_simp
  simp only [sum4] at hfactor; simp_rw [hfactor]; simp only [← Finset.mul_sum]
  rw [sum_stratifiedPerm_split n s]
  simp_rw [piSplitAt_symm_dagger]; rw [Finset.sum_comm]
  suffices hinner : ∀ π' : OtherPerms n s,
      (∑ σ : Equiv.Perm (Fin (n s)), sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
        (a s i₁ j₁ * g (stratifiedPermStat a (splitPerm n s (permDaggerStep i₁ i₂ j₁ j₂ σ) π')))) =
      0 by simp only [sum4] at hinner; rw [Finset.sum_eq_zero fun π' _ ↦ hinner π', mul_zero]
  intro π'; rw [sum4_comm_outer]
  have hmul : (sum4 fun i₁ i₂ j₁ j₂ ↦ ∑ σ : Equiv.Perm (Fin (n s)),
      couplingWeight i₁ i₂ j₁ j₂ *
        (a s i₁ j₁ * g (stratifiedPermStat a (splitPerm n s (permDaggerStep i₁ i₂ j₁ j₂ σ) π')))) =
      sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * ∑ σ : Equiv.Perm (Fin (n s)),
        (a s i₁ j₁ * g (stratifiedPermStat a (splitPerm n s (permDaggerStep i₁ i₂ j₁ j₂ σ) π'))) :=
    sum4_congr fun _ _ _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hmul]
  change ∑ i₁ : Fin (n s), ∑ i₂ : Fin (n s), ∑ j₁ : Fin (n s), ∑ j₂ : Fin (n s),
    couplingWeight i₁ i₂ j₁ j₂ * ∑ σ : Equiv.Perm (Fin (n s)), a s i₁ j₁ * g (stratifiedPermStat a
      (splitPerm n s (σ * bolthausenTau i₁ i₂ (σ.symm j₁) (σ.symm j₂)) π')) = 0
  rw [sum_couplingWeight_bolthausenDagger (hn s) (fun i₁ j₁ ρ ↦
    a s i₁ j₁ * g (stratifiedPermStat a (splitPerm n s ρ π')))]
  suffices h0 : (∑ i₁ : Fin (n s), ∑ j₁ : Fin (n s), ∑ ρ : Equiv.Perm (Fin (n s)),
      a s i₁ j₁ * g (stratifiedPermStat a (splitPerm n s ρ π'))) = 0 by rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun i₁ _ ↦ ?_; simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hcent.2 s i₁, zero_mul]

private lemma stratifiedPermStat_star_sub_dagger_eq {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (s : Fin S)
    {i₁ i₂ j₁ j₂ : Fin (n s)} (h : i₁ = i₂ ↔ j₁ = j₂) (π : StratifiedPerm n) :
    stratifiedPermStat a (bolthausenStar s i₁ i₂ j₁ j₂ π) -
      stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π) =
      (a s i₁ j₁ + a s i₂ j₂ - a s i₁ j₂ - a s i₂ j₁) / Real.sqrt (stratifiedArrayVar a) := by
  simp only [stratifiedPermStat_def, ← sub_div]; congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have hrest1 : (∑ s' ∈ Finset.univ.erase s, ∑ i : Fin (n s'),
      a s' i (bolthausenStar s i₁ i₂ j₁ j₂ π s' i)) =
      ∑ s' ∈ Finset.univ.erase s, ∑ i : Fin (n s'), a s' i (π s' i) :=
    Finset.sum_congr rfl fun s' hs' ↦ by simp [Finset.ne_of_mem_erase hs']
  have hrest2 : (∑ s' ∈ Finset.univ.erase s, ∑ i : Fin (n s'),
      a s' i (bolthausenDagger s i₁ i₂ j₁ j₂ π s' i)) =
      ∑ s' ∈ Finset.univ.erase s, ∑ i : Fin (n s'), a s' i (π s' i) :=
    Finset.sum_congr rfl fun s' hs' ↦ by simp [Finset.ne_of_mem_erase hs']
  rw [hrest1, hrest2, add_sub_add_right_eq_sub]; by_cases h12 : i₁ = i₂
  · subst h12; simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have hi₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hi₂, ← Finset.add_sum_erase _ _ hi₂]
    have hother : (∑ i ∈ (Finset.univ.erase i₁).erase i₂,
        a s i (bolthausenStar s i₁ i₂ j₁ j₂ π s i)) =
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂, a s i (bolthausenDagger s i₁ i₂ j₁ j₂ π s i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            (Finset.mem_erase.mp hi).1]
    rw [hother, bolthausenStar_apply_fst h π, bolthausenStar_apply_snd h π,
      bolthausenDagger_apply_fst h π, bolthausenDagger_apply_snd h π]; ring

private lemma sum_couplingWeight_inner_i₂_j₂ {m : ℕ} (hm : 2 ≤ m) (i₁ j₁ : Fin m) :
    (∑ i₂ : Fin m, ∑ j₂ : Fin m, couplingWeight i₁ i₂ j₁ j₂) = (m : ℝ)⁻¹ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
  have h0 : (∑ j₂ ∈ Finset.univ.erase j₁, couplingWeight i₁ i₁ j₁ j₂) = 0 :=
    Finset.sum_eq_zero fun j₂ hj₂ ↦ by simp [(Finset.ne_of_mem_erase hj₂).symm]
  rw [h0, add_zero]
  have hoff : (∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : Fin m, couplingWeight i₁ i₂ j₁ j₂) =
      ((m : ℝ) - 1) * (m : ℝ)⁻¹ ^ 3 := by
    have ht : ∀ i₂ ∈ Finset.univ.erase i₁,
        (∑ j₂ : Fin m, couplingWeight i₁ i₂ j₁ j₂) = (m : ℝ)⁻¹ ^ 3 := by
      intro i₂ hi₂; have hi : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      have hw0 : couplingWeight i₁ i₂ j₁ j₁ = 0 := by simp [hi]
      have hw1 : ∀ j₂ ∈ Finset.univ.erase j₁,
          couplingWeight i₁ i₂ j₁ j₂ = (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹ := fun j₂ hj₂ ↦
        couplingWeight_offDiag hi (Finset.ne_of_mem_erase hj₂).symm
      rw [hw0, zero_add, Finset.sum_congr rfl hw1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hm1_cast]; field_simp
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm1_cast]
  rw [hoff, couplingWeight_diag]; field_simp; ring

private lemma sum_couplingWeight_fst_left' {m : ℕ} (hm : 2 ≤ m) (h : Fin m → Fin m → ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * h i₁ j₁) =
      (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, h i j := by
  have hre : sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * h i₁ j₁) =
      ∑ i₁ : Fin m, ∑ j₁ : Fin m,
        (∑ i₂ : Fin m, ∑ j₂ : Fin m, couplingWeight i₁ i₂ j₁ j₂) * h i₁ j₁ := by
    simp only [sum4]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [← Finset.sum_mul]
  rw [hre]; simp_rw [sum_couplingWeight_inner_i₂_j₂ hm, ← Finset.mul_sum]

private lemma sum_couplingWeight_swap {m : ℕ} (F : Fin m → Fin m → Fin m → Fin m → ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * F i₁ i₂ j₁ j₂) =
      sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * F i₂ i₁ j₂ j₁) := by
  simp only [sum4]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [couplingWeight_swap_pair]

private lemma sum_couplingWeight_swap_i {m : ℕ} (F : Fin m → Fin m → Fin m → Fin m → ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * F i₁ i₂ j₁ j₂) =
      sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * F i₂ i₁ j₁ j₂) := by
  simp only [sum4]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [couplingWeight_swap_fst]

private lemma sum_couplingWeight_fst_right {m : ℕ} (hm : 2 ≤ m) (h : Fin m → Fin m → ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * h i₁ j₂) =
      (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, h i j := by
  have hsw : sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * h i₁ j₂) =
      sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * h i₁ j₁) := by
    simp only [sum4]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [couplingWeight_swap_pair, couplingWeight_swap_fst]
  rw [hsw, sum_couplingWeight_fst_left' hm h]

private lemma sum_couplingWeight_row_cross_zero {m : ℕ} (hm : 2 ≤ m) (b : Fin m → Fin m → ℝ)
    (hrow : ∀ i, ∑ j : Fin m, b i j = 0) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (b i₁ j₁ * b i₁ j₂)) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  set Q : ℝ := ∑ i : Fin m, ∑ j : Fin m, (b i j) ^ 2
  set c : ℝ := (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹
  rw [sum4_congr fun i₁ i₂ j₁ j₂ ↦ couplingWeight_split i₁ i₂ j₁ j₂ (b i₁ j₁ * b i₁ j₂), sum4_add]
  have hd : sum4 (fun i₁ i₂ j₁ j₂ ↦
      if i₁ = i₂ ∧ j₁ = j₂ then (m : ℝ)⁻¹ ^ 3 * (b i₁ j₁ * b i₁ j₂) else 0) =
      (m : ℝ)⁻¹ ^ 3 * Q := by
    have hite2 : ∀ x x_1 : Fin m, (∑ x_2 : Fin m, ∑ x_3 : Fin m,
        if x = x_1 then if x_2 = x_3 then (m : ℝ)⁻¹ ^ 3 * (b x x_2 * b x x_3) else 0 else 0) =
        if x = x_1 then (m : ℝ)⁻¹ ^ 3 * ∑ x_2 : Fin m, b x x_2 ^ 2 else 0 := fun x x_1 ↦ by
      by_cases h : x = x_1 <;> simp [h, ← Finset.mul_sum, sq]
    simp only [sum4, ite_and]; simp_rw [hite2]; simp [← Finset.mul_sum, Q]
  have step1 : ∀ i₁ i₂ j₁ : Fin m,
      (∑ j₂ : Fin m, if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then c * (b i₁ j₁ * b i₁ j₂) else 0) =
      if i₁ ≠ i₂ then -(c * (b i₁ j₁) ^ 2) else 0 := by
    intro i₁ i₂ j₁; by_cases hi : i₁ = i₂
    · subst hi; simp
    · simp only [hi, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
        ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      have herr : ∀ j₂ ∈ Finset.univ.erase j₁,
          (if j₁ ≠ j₂ then c * (b i₁ j₁ * b i₁ j₂) else 0) = c * b i₁ j₁ * b i₁ j₂ :=
        fun j₂ hj₂ ↦ by
          simp only [(Finset.ne_of_mem_erase hj₂).symm, ne_eq, not_false_eq_true, ↓reduceIte,
            mul_assoc]
      rw [Finset.sum_congr rfl herr, ← Finset.mul_sum]
      have hsum_j2 : ∑ j₂ ∈ Finset.univ.erase j₁, b i₁ j₂ = -b i₁ j₁ := by
        have := hrow i₁; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)] at this; linarith
      rw [hsum_j2]; ring
  dsimp only [c] at step1; simp only [sum4]; simp_rw [step1]
  have step2 : ∀ i₁ j₁ : Fin m,
      (∑ i₂ : Fin m, if i₁ ≠ i₂ then -(c * (b i₁ j₁) ^ 2) else 0) =
      -((m : ℝ)⁻¹ ^ 3 * (b i₁ j₁) ^ 2) := by
    intro i₁ j₁; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), zero_add]
    have herr : ∀ i₂ ∈ Finset.univ.erase i₁,
        (if i₁ ≠ i₂ then -(c * (b i₁ j₁) ^ 2) else 0) = -(c * (b i₁ j₁) ^ 2) := fun i₂ hi₂ ↦ by
      simp only [(Finset.ne_of_mem_erase hi₂).symm, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [Finset.sum_congr rfl herr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm1_cast]; dsimp only [c]; field_simp
  have hswap2 : ∀ i₁ : Fin m, (∑ i₂ : Fin m, ∑ j₁ : Fin m,
      if i₁ ≠ i₂ then -(c * (b i₁ j₁) ^ 2) else 0) =
      ∑ j₁ : Fin m, ∑ i₂ : Fin m, if i₁ ≠ i₂ then -(c * (b i₁ j₁) ^ 2) else 0 :=
    fun _ ↦ Finset.sum_comm
  dsimp only [c] at hswap2 step2; simp_rw [hswap2]; simp_rw [step2]
  have hneg : (∑ i₁ : Fin m, ∑ j₁ : Fin m, -((m : ℝ)⁻¹ ^ 3 * (b i₁ j₁) ^ 2)) =
      -((m : ℝ)⁻¹ ^ 3 * Q) := by
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Q]
  rw [hneg]
  change sum4 (fun i₁ i₂ j₁ j₂ ↦
    if i₁ = i₂ ∧ j₁ = j₂ then (m : ℝ)⁻¹ ^ 3 * (b i₁ j₁ * b i₁ j₂) else 0) + _ = 0
  rw [hd]; ring

private lemma sum_couplingWeight_cross_moments {m : ℕ} (hm : 2 ≤ m) (b : Fin m → Fin m → ℝ)
    (hcol : ∀ j, ∑ i : Fin m, b i j = 0) (hrow : ∀ i, ∑ j : Fin m, b i j = 0) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
      (b i₁ j₁ * (b i₁ j₁ + b i₂ j₂ - b i₁ j₂ - b i₂ j₁))) =
    (m : ℝ)⁻¹ * ((m : ℝ) - 1)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, (b i j) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set Q : ℝ := ∑ i : Fin m, ∑ j : Fin m, (b i j) ^ 2
  have h1 : sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (b i₁ j₁ * b i₁ j₁)) =
      (m : ℝ)⁻¹ ^ 2 * Q := by
    convert sum_couplingWeight_fst_left' hm (fun i j ↦ b i j * b i j) using 2; simp only [Q, sq]
  have h2 : sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (b i₁ j₁ * b i₂ j₂)) =
      (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) - 1)⁻¹ * Q := by
    rw [sum4_congr fun i₁ i₂ j₁ j₂ ↦ couplingWeight_split i₁ i₂ j₁ j₂ (b i₁ j₁ * b i₂ j₂), sum4_add]
    have hd : sum4 (fun i₁ i₂ j₁ j₂ ↦
        if i₁ = i₂ ∧ j₁ = j₂ then (m : ℝ)⁻¹ ^ 3 * (b i₁ j₁ * b i₂ j₂) else 0) =
        (m : ℝ)⁻¹ ^ 3 * Q := by
      have hite2 : ∀ x x_1 : Fin m, (∑ x_2 : Fin m, ∑ x_3 : Fin m,
          if x = x_1 then if x_2 = x_3 then (m : ℝ)⁻¹ ^ 3 * (b x x_2 * b x_1 x_3) else 0 else 0) =
          if x = x_1 then (m : ℝ)⁻¹ ^ 3 * ∑ x_2 : Fin m, b x x_2 ^ 2 else 0 := fun x x_1 ↦ by
        by_cases h : x = x_1 <;> simp [h, ← Finset.mul_sum, sq]
      simp only [sum4, ite_and]; simp_rw [hite2]; simp [← Finset.mul_sum, Q]
    have step1 : ∀ i₁ i₂ j₁ : Fin m,
        (∑ j₂ : Fin m, if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then b i₁ j₁ * b i₂ j₂ else 0) =
        if i₁ ≠ i₂ then -(b i₁ j₁ * b i₂ j₁) else 0 := by
      intro i₁ i₂ j₁; by_cases hi : i₁ = i₂
      · subst hi; simp
      · simp only [hi, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
          ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), zero_add]
        have herr : ∀ j₂ ∈ Finset.univ.erase j₁,
            (if j₁ ≠ j₂ then b i₁ j₁ * b i₂ j₂ else 0) = b i₁ j₁ * b i₂ j₂ := fun j₂ hj₂ ↦ by
          simp only [(Finset.ne_of_mem_erase hj₂).symm, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_congr rfl herr, ← Finset.mul_sum]
        have hsum_j2 : ∑ j₂ ∈ Finset.univ.erase j₁, b i₂ j₂ = -b i₂ j₁ := by
          have := hrow i₂; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)] at this; linarith
        rw [hsum_j2]; ring
    have step2 : ∀ i₁ : Fin m,
        (∑ i₂ : Fin m, ∑ j₁ : Fin m, if i₁ ≠ i₂ then -(b i₁ j₁ * b i₂ j₁) else 0) =
        ∑ j₁ : Fin m, (b i₁ j₁) ^ 2 := by
      intro i₁; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      have herr : ∀ i₂ ∈ Finset.univ.erase i₁,
          (if i₁ ≠ i₂ then -(b i₁ j₁ * b i₂ j₁) else 0) = -(b i₁ j₁ * b i₂ j₁) := fun i₂ hi₂ ↦ by
        simp only [(Finset.ne_of_mem_erase hi₂).symm, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Finset.sum_congr rfl herr, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hsum_i2 : ∑ i₂ ∈ Finset.univ.erase i₁, b i₂ j₁ = -b i₁ j₁ := by
        have := hcol j₁; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at this; linarith
      rw [hsum_i2]; ring
    have hfactor_o : (sum4 fun i₁ i₂ j₁ j₂ ↦
        if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹ * (b i₁ j₁ * b i₂ j₂) else 0) =
        (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹ *
          sum4 (fun i₁ i₂ j₁ j₂ ↦ if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then b i₁ j₁ * b i₂ j₂ else 0) := by
      rw [← sum4_mul_left]; exact sum4_congr fun _ _ _ _ ↦ by split_ifs <;> ring
    rw [hd, hfactor_o]; simp only [sum4, sq]; simp_rw [step1, step2, Q]; field_simp; ring
  have h4 : sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (b i₁ j₁ * b i₂ j₁)) = 0 := by
    have hcw_sym : ∀ i₁ i₂ j₁ j₂ : Fin m,
        couplingWeight i₁ i₂ j₁ j₂ = couplingWeight j₁ j₂ i₁ i₂ := fun i₁ i₂ j₁ j₂ ↦ by
      simp only [couplingWeight_def, and_comm]
    have htr : sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (b i₁ j₁ * b i₂ j₁)) =
        sum4 (fun j₁ j₂ i₁ i₂ ↦ couplingWeight j₁ j₂ i₁ i₂ * (b i₁ j₁ * b i₂ j₁)) := by
      simp only [sum4]
      rw [sum4_congr_ring fun _ _ _ _ ↦ by rw [hcw_sym]]
      calc ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, couplingWeight j₁ j₂ i₁ i₂ * (b i₁ j₁ * b i₂ j₁)
          = ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, couplingWeight j₁ j₂ i₁ i₂ * (b i₁ j₁ * b i₂ j₁) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j₁, ∑ i₁, ∑ i₂, ∑ j₂, couplingWeight j₁ j₂ i₁ i₂ * (b i₁ j₁ * b i₂ j₁) :=
              Finset.sum_comm
        _ = ∑ j₁, ∑ i₁, ∑ j₂, ∑ i₂, couplingWeight j₁ j₂ i₁ i₂ * (b i₁ j₁ * b i₂ j₁) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j₁, ∑ j₂, ∑ i₁, ∑ i₂, couplingWeight j₁ j₂ i₁ i₂ * (b i₁ j₁ * b i₂ j₁) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [htr]; exact sum_couplingWeight_row_cross_zero hm (fun j i ↦ b i j) hcol
  have hexp : sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
        (b i₁ j₁ * (b i₁ j₁ + b i₂ j₂ - b i₁ j₂ - b i₂ j₁))) =
      sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (b i₁ j₁ * b i₁ j₁)) +
      sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (b i₁ j₁ * b i₂ j₂)) -
      sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (b i₁ j₁ * b i₁ j₂)) -
      sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (b i₁ j₁ * b i₂ j₁)) := by
    simp only [sum4, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact sum4_congr_ring fun _ _ _ _ ↦ by ring
  rw [hexp, h1, h2, sum_couplingWeight_row_cross_zero hm b hrow, h4]; field_simp; ring

/-- Substep 2 (Eqs. A.11–A.16): `A₂ = E_π[g'(T^π)]` when `a` is centered and `σ_n^2 > 0`. -/
theorem stein_coupling_A2_eq {S : ℕ} {n : Fin S → ℕ}
    (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s)
    {a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ}
    (hcent : IsCenteredStratifiedArray a) (hσ : 0 < stratifiedArrayVar a) (g' : ℝ → ℝ) :
    steinCouplingA2 a g' =
      ∫ π, g' (stratifiedPermStat a π) ∂(uniformStratifiedPermMeasure n) := by
  have hN_ne : (∑ s : Fin S, (n s : ℝ)) ≠ 0 := ne_of_gt (totalSampleSize_pos hS hn)
  have hσ_ne : stratifiedArrayVar a ≠ 0 := ne_of_gt hσ
  rw [integral_uniformStratifiedPermMeasure]; simp only [steinCouplingA2, coupledExpectation]
  congr 1
  set N : ℝ := ∑ s' : Fin S, (n s' : ℝ)
  set Vinv : ℝ := (stratifiedArrayVar a)⁻¹
  let cross := fun (s : Fin S) (i₁ i₂ j₁ j₂ : Fin (n s)) ↦
    a s i₁ j₁ * (a s i₁ j₁ + a s i₂ j₂ - a s i₁ j₂ - a s i₂ j₁)
  have hdiff : ∀ (s : Fin S) (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n),
      couplingWeight i₁ i₂ j₁ j₂ *
        (N * (Real.sqrt (stratifiedArrayVar a))⁻¹ * a s i₁ j₁ *
          (stratifiedPermStat a (bolthausenStar s i₁ i₂ j₁ j₂ π) -
            stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π)) *
          g' (stratifiedPermStat a π)) =
      (couplingWeight i₁ i₂ j₁ j₂ * (N * Vinv * cross s i₁ i₂ j₁ j₂)) *
        g' (stratifiedPermStat a π) := by
    intro s i₁ i₂ j₁ j₂ π; by_cases hiff : i₁ = i₂ ↔ j₁ = j₂
    · rw [stratifiedPermStat_star_sub_dagger_eq a s hiff π, div_eq_inv_mul]
      have hsq : (Real.sqrt (stratifiedArrayVar a))⁻¹ * (Real.sqrt (stratifiedArrayVar a))⁻¹ =
          Vinv := by rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hσ)]
      calc
        _ = couplingWeight i₁ i₂ j₁ j₂ * (N *
              ((Real.sqrt (stratifiedArrayVar a))⁻¹ * (Real.sqrt (stratifiedArrayVar a))⁻¹) *
              cross s i₁ i₂ j₁ j₂) * g' (stratifiedPermStat a π) := by dsimp only [cross]; ring
        _ = _ := by rw [hsq]
    · simp [couplingWeight_eq_zero_of_not_iff hiff]
  refine Finset.sum_congr rfl fun π _ ↦ ?_; simp_rw [hdiff]
  simp only [← mul_assoc, ← Finset.sum_mul]
  suffices hcoeff : (∑ s : Fin S, ((n s : ℝ) / N) *
      sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (N * Vinv * cross s i₁ i₂ j₁ j₂)) = 1 by
    simp only [sum4, mul_assoc] at hcoeff; simp only [mul_assoc]; rw [hcoeff, one_mul]
  have hs_coeff : ∀ s : Fin S, ((n s : ℝ) / N) *
      (sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (N * Vinv * cross s i₁ i₂ j₁ j₂)) =
      Vinv * (((n s : ℝ) - 1)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), (a s i j) ^ 2) := by
    intro s
    have hfac : (sum4 fun i₁ i₂ j₁ j₂ ↦
        couplingWeight i₁ i₂ j₁ j₂ * (N * Vinv * cross s i₁ i₂ j₁ j₂)) =
        N * Vinv * sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * cross s i₁ i₂ j₁ j₂ := by
      rw [← sum4_mul_left]; exact sum4_congr fun _ _ _ _ ↦ by ring
    rw [hfac, sum_couplingWeight_cross_moments (hn s) (a s) (hcent.1 s) (hcent.2 s)]
    have hns_ne : (n s : ℝ) ≠ 0 := by have : 2 ≤ n s := hn s; exact_mod_cast (by omega : n s ≠ 0)
    field_simp
  rw [Finset.sum_congr rfl fun s _ ↦ hs_coeff s, ← Finset.mul_sum]
  change Vinv * stratifiedArrayVar a = 1; exact inv_mul_cancel₀ hσ_ne

private lemma am_gm_nonneg_mul (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by
  have h : 0 ≤ (x - y) ^ 2 := sq_nonneg _; nlinarith

private lemma indicator_four_case_bound {ε u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    u * v * (if ε < w then (1 : ℝ) else 0) ≤
      (if ε < u then u ^ 2 else 0) + (if ε < v then v ^ 2 else 0) +
        2 * (if ε < w then w ^ 2 else 0) := by
  by_cases hwc : ε < w
  · simp only [hwc, ↓reduceIte, mul_one]
    by_cases huc : ε < u <;> by_cases hvc : ε < v
    · simp only [huc, hvc, ↓reduceIte]
      have h1 : 0 ≤ (u - v) ^ 2 := sq_nonneg _; have h2 : 0 ≤ w ^ 2 := sq_nonneg _; nlinarith
    · simp only [huc, hvc, ↓reduceIte]; push Not at hvc
      have hvw : u * v ≤ u * w := mul_le_mul_of_nonneg_left (hvc.trans (le_of_lt hwc)) hu
      have h1 : 0 ≤ (u - w) ^ 2 := sq_nonneg _; nlinarith
    · simp only [huc, hvc, ↓reduceIte]; push Not at huc
      have huw : u * v ≤ w * v := mul_le_mul_of_nonneg_right (huc.trans (le_of_lt hwc)) hv
      have h1 : 0 ≤ (v - w) ^ 2 := sq_nonneg _; nlinarith
    · simp only [huc, hvc, ↓reduceIte]; push Not at huc hvc
      have huv : u * v ≤ w * w :=
        mul_le_mul (huc.trans (le_of_lt hwc)) (hvc.trans (le_of_lt hwc)) hv hw
      nlinarith [sq w]
  · simp only [hwc, ↓reduceIte, mul_zero, add_zero]; split_ifs <;> positivity

private lemma mvt_lipschitz_remainder_bound {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    {M₀ L : ℝ} (_hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    (hbound : ∀ x, |g' x| ≤ M₀) (hlip : ∀ x y, |g' x - g' y| ≤ L * |x - y|)
    (x₀ x₁ x₂ : ℝ) :
    |g x₂ - g x₁ - (x₂ - x₁) * g' x₀| ≤
      min (2 * M₀) (L * (|x₁ - x₀| + |x₂ - x₁|)) * |x₂ - x₁| := by
  let C : ℝ := min (2 * M₀) (L * (|x₁ - x₀| + |x₂ - x₁|))
  have hderiv : ∀ c ∈ Set.uIcc x₁ x₂,
      HasDerivWithinAt (fun x ↦ g x - g' x₀ * x) (g' c - g' x₀) (Set.uIcc x₁ x₂) c := fun c _ ↦ by
    have hd : HasDerivWithinAt (g - fun y ↦ g' x₀ * id y) (g' c - g' x₀ * 1)
        (Set.uIcc x₁ x₂) c :=
      ((hg c).sub ((hasDerivAt_id c).const_mul (g' x₀))).hasDerivWithinAt
    rw [mul_one] at hd
    exact hd.congr (f₁ := fun x ↦ g x - g' x₀ * x)
      (fun x _ ↦ by simp [Pi.sub_apply]) (by simp [Pi.sub_apply])
  have hC : ∀ c ∈ Set.uIcc x₁ x₂, ‖g' c - g' x₀‖ ≤ C := by
    intro c hc; rw [Real.norm_eq_abs]; refine le_min ?_ ?_
    · calc |g' c - g' x₀| ≤ |g' c| + |g' x₀| := abs_sub _ _
        _ ≤ M₀ + M₀ := add_le_add (hbound c) (hbound x₀)
        _ = 2 * M₀ := by ring
    · have hc1 : |c - x₁| ≤ |x₂ - x₁| := by
        rw [Set.mem_uIcc] at hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          linarith
      calc |g' c - g' x₀| ≤ L * |c - x₀| := hlip c x₀
        _ ≤ L * (|c - x₁| + |x₁ - x₀|) := mul_le_mul_of_nonneg_left (abs_sub_le c x₁ x₀) hL
        _ ≤ L * (|x₁ - x₀| + |x₂ - x₁|) := mul_le_mul_of_nonneg_left (by linarith) hL
  have hmv := (convex_uIcc x₁ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hC Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [C, Real.norm_eq_abs, show (g x₂ - g' x₀ * x₂) - (g x₁ - g' x₀ * x₁) =
    g x₂ - g x₁ - (x₂ - x₁) * g' x₀ by ring] using hmv

private lemma sum_perm_apply_eq {m : ℕ} (hm : 2 ≤ m) (i : Fin m) (f : Fin m → ℝ) :
    (∑ σ : Equiv.Perm (Fin m), f (σ i)) =
      (m : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ j : Fin m, f j := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hstep : ∀ k : Fin m,
      (∑ σ : Equiv.Perm (Fin m), f (σ i)) = ∑ σ : Equiv.Perm (Fin m), f (σ k) := fun k ↦ by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i k))]; simp [Equiv.Perm.mul_apply]
  have htot : (m : ℝ) * ∑ σ : Equiv.Perm (Fin m), f (σ i) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ j : Fin m, f j := by
    calc (m : ℝ) * ∑ σ : Equiv.Perm (Fin m), f (σ i)
        = ∑ _k : Fin m, ∑ σ : Equiv.Perm (Fin m), f (σ i) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ k : Fin m, ∑ σ : Equiv.Perm (Fin m), f (σ k) := Finset.sum_congr rfl fun k _ ↦ hstep k
      _ = ∑ σ : Equiv.Perm (Fin m), ∑ k : Fin m, f (σ k) := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin m), ∑ j : Fin m, f j :=
            Finset.sum_congr rfl fun σ _ ↦ Equiv.sum_comp σ f
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ j : Fin m, f j := by
            simp [Finset.sum_const, nsmul_eq_mul]
  field_simp; linarith

private lemma sum_perm_symm_apply_eq {m : ℕ} (hm : 2 ≤ m) (j : Fin m) (f : Fin m → ℝ) :
    (∑ σ : Equiv.Perm (Fin m), f (σ.symm j)) =
      (m : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ i : Fin m, f i := by
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
  simpa [Equiv.Perm.inv_def] using sum_perm_apply_eq hm j f

private def couplePair {m : ℕ} (k : Fin 12) (i₁ i₂ j₁ j₂ : Fin m) (σ : Equiv.Perm (Fin m)) :
    Fin m × Fin m :=
  match k with
  | 0 => (i₁, j₁) | 1 => (i₂, j₂) | 2 => (i₁, j₂) | 3 => (i₂, j₁)
  | 4 => (i₁, σ i₁) | 5 => (i₂, σ i₂) | 6 => (σ.symm j₁, j₁) | 7 => (σ.symm j₂, j₂)
  | 8 => (σ.symm j₁, σ i₁) | 9 => (σ.symm j₁, σ i₂)
  | 10 => (σ.symm j₂, σ i₁) | 11 => (σ.symm j₂, σ i₂)

private def coupleVal {m : ℕ} (u : Fin m → Fin m → ℝ) (k : Fin 12)
    (i₁ i₂ j₁ j₂ : Fin m) (σ : Equiv.Perm (Fin m)) : ℝ :=
  let p := couplePair k i₁ i₂ j₁ j₂ σ; u p.1 p.2

private abbrev CoupleFn (m : ℕ) :=
  Fin m → Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → ℝ

private noncomputable def stratumCoupledAvg {m : ℕ} (Φ : CoupleFn m) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin m), sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * Φ i₁ i₂ j₁ j₂ σ

private lemma stratumCoupledAvg_add {m : ℕ} (Φ Ψ : CoupleFn m) :
    stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦ Φ i₁ i₂ j₁ j₂ σ + Ψ i₁ i₂ j₁ j₂ σ) =
      stratumCoupledAvg Φ + stratumCoupledAvg Ψ := by
  simp only [stratumCoupledAvg, mul_add, sum4_add, Finset.sum_add_distrib]

private lemma stratumCoupledAvg_const_mul {m : ℕ} (c : ℝ) (Φ : CoupleFn m) :
    stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦ c * Φ i₁ i₂ j₁ j₂ σ) = c * stratumCoupledAvg Φ := by
  simp only [stratumCoupledAvg]
  have h : ∀ σ, sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * (c * Φ i₁ i₂ j₁ j₂ σ)) =
      c * sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * Φ i₁ i₂ j₁ j₂ σ) := fun _ ↦ by
    rw [← sum4_mul_left]; exact sum4_congr fun _ _ _ _ ↦ by ring
  simp_rw [h, ← Finset.mul_sum]; ring

private lemma stratumCoupledAvg_mono {m : ℕ} (hm : 2 ≤ m) {Φ Ψ : CoupleFn m}
    (h : ∀ i₁ i₂ j₁ j₂ σ, Φ i₁ i₂ j₁ j₂ σ ≤ Ψ i₁ i₂ j₁ j₂ σ) :
    stratumCoupledAvg Φ ≤ stratumCoupledAvg Ψ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  simp only [stratumCoupledAvg]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun σ _ ↦ sum4_le_sum4 fun i₁ i₂ j₁ j₂ ↦ ?_)
    (inv_nonneg.mpr (le_of_lt hcard_pos))
  exact mul_le_mul_of_nonneg_left (h i₁ i₂ j₁ j₂ σ) (couplingWeight_nonneg hm i₁ i₂ j₁ j₂)

private lemma stratumCoupledAvg_sum {m : ℕ} {ι : Type*} (s : Finset ι) (Φ : ι → CoupleFn m) :
    stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦ ∑ r ∈ s, Φ r i₁ i₂ j₁ j₂ σ) =
      ∑ r ∈ s, stratumCoupledAvg (Φ r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stratumCoupledAvg, sum4]
  | @insert r s hr ih => simp_rw [Finset.sum_insert hr]; rw [stratumCoupledAvg_add, ih]

private lemma stratum_coupleVal_avg {m : ℕ} (hm : 2 ≤ m) (h : Fin m → Fin m → ℝ) (k : Fin 12) :
    stratumCoupledAvg (coupleVal h k) = (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, h i j := by
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h0 : stratumCoupledAvg (fun i₁ _ j₁ _ _ ↦ h i₁ j₁) =
      (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, h i j := by
    simp only [stratumCoupledAvg]; rw [sum_couplingWeight_fst_left' hm h, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
  have h2 : stratumCoupledAvg (fun i₁ _ _ j₂ _ ↦ h i₁ j₂) =
      (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, h i j := by
    simp only [stratumCoupledAvg]; rw [sum_couplingWeight_fst_right hm h, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
  have h4 : stratumCoupledAvg (fun i₁ _ _ _ σ ↦ h i₁ (σ i₁)) =
      (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, h i j := by
    simp only [stratumCoupledAvg]
    have hs : ∀ σ : Equiv.Perm (Fin m),
        sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * h i₁ (σ i₁)) =
        (m : ℝ)⁻¹ ^ 2 * (m : ℝ) * ∑ i : Fin m, h i (σ i) := fun σ ↦ by
      rw [sum_couplingWeight_fst_left' hm (fun i _ ↦ h i (σ i))]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, mul_assoc]
    simp_rw [hs, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hperm : (∑ i : Fin m, ∑ σ : Equiv.Perm (Fin m), h i (σ i)) =
        ∑ i : Fin m, (m : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ j : Fin m, h i j :=
      Finset.sum_congr rfl fun i _ ↦ sum_perm_apply_eq hm i (h i)
    rw [hperm]; simp_rw [← Finset.mul_sum]; field_simp
  have h6 : stratumCoupledAvg (fun _ _ j₁ _ σ ↦ h (σ.symm j₁) j₁) =
      (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, h i j := by
    simp only [stratumCoupledAvg]
    have hs : ∀ σ : Equiv.Perm (Fin m),
        sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * h (σ.symm j₁) j₁) =
        (m : ℝ)⁻¹ ^ 2 * (m : ℝ) * ∑ j : Fin m, h (σ.symm j) j := fun σ ↦ by
      rw [sum_couplingWeight_fst_left' hm (fun _ j ↦ h (σ.symm j) j), Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, mul_assoc]
    simp_rw [hs, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hperm : (∑ j : Fin m, ∑ σ : Equiv.Perm (Fin m), h (σ.symm j) j) =
        ∑ j : Fin m, (m : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ i : Fin m, h i j :=
      Finset.sum_congr rfl fun j _ ↦ sum_perm_symm_apply_eq hm j (fun i ↦ h i j)
    rw [hperm]; simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]; field_simp
  have h8 : stratumCoupledAvg (fun i₁ _ j₁ _ σ ↦ h (σ.symm j₁) (σ i₁)) =
      (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, h i j := by
    simp only [stratumCoupledAvg]
    have hs : ∀ σ : Equiv.Perm (Fin m),
        sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * h (σ.symm j₁) (σ i₁)) =
        (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, h i j := fun σ ↦ by
      rw [sum_couplingWeight_fst_left' hm (fun i₁ j₁ ↦ h (σ.symm j₁) (σ i₁)), Finset.sum_comm]
      congr 1; rw [Equiv.sum_comp σ.symm (fun j ↦ ∑ i, h j (σ i))]
      exact Finset.sum_congr rfl fun j _ ↦ Equiv.sum_comp σ (fun i ↦ h j i)
    simp_rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
  have hswap_avg : ∀ F : CoupleFn m,
      stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦ F i₂ i₁ j₂ j₁ σ) = stratumCoupledAvg F := fun F ↦ by
    simp only [stratumCoupledAvg]; congr 1
    exact Finset.sum_congr rfl fun σ _ ↦
      (sum_couplingWeight_swap (fun i₁ i₂ j₁ j₂ ↦ F i₁ i₂ j₁ j₂ σ)).symm
  have hswap_i : ∀ F : CoupleFn m,
      stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦ F i₂ i₁ j₁ j₂ σ) = stratumCoupledAvg F := fun F ↦ by
    simp only [stratumCoupledAvg]; congr 1
    exact Finset.sum_congr rfl fun σ _ ↦
      (sum_couplingWeight_swap_i (fun i₁ i₂ j₁ j₂ ↦ F i₁ i₂ j₁ j₂ σ)).symm
  fin_cases k
  · exact h0
  · dsimp only [coupleVal, couplePair]; exact (hswap_avg (fun i₁ _ j₁ _ _ ↦ h i₁ j₁)).trans h0
  · exact h2
  · dsimp only [coupleVal, couplePair]; exact (hswap_avg (fun i₁ _ _ j₂ _ ↦ h i₁ j₂)).trans h2
  · exact h4
  · dsimp only [coupleVal, couplePair]; exact (hswap_avg (fun i₁ _ _ _ σ ↦ h i₁ (σ i₁))).trans h4
  · exact h6
  · dsimp only [coupleVal, couplePair]
    exact (hswap_avg (fun _ _ j₁ _ σ ↦ h (σ.symm j₁) j₁)).trans h6
  · exact h8
  · dsimp only [coupleVal, couplePair]
    exact (hswap_i (fun i₁ _ j₁ _ σ ↦ h (σ.symm j₁) (σ i₁))).trans h8
  · dsimp only [coupleVal, couplePair]
    exact (hswap_avg (fun _ i₂ j₁ _ σ ↦ h (σ.symm j₁) (σ i₂))).trans
      ((hswap_i (fun i₁ _ j₁ _ σ ↦ h (σ.symm j₁) (σ i₁))).trans h8)
  · dsimp only [coupleVal, couplePair]
    exact (hswap_avg (fun i₁ _ j₁ _ σ ↦ h (σ.symm j₁) (σ i₁))).trans h8

private noncomputable def steinRemainderIntegrand {m : ℕ} (u : Fin m → Fin m → ℝ)
    (M₀ L ε : ℝ) (i₁ i₂ j₁ j₂ : Fin m) (σ : Equiv.Perm (Fin m)) : ℝ :=
  2 * M₀ * (coupleVal u 0 i₁ i₂ j₁ j₂ σ *
    (∑ r : Fin 4, coupleVal u (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ) *
    (∑ q : Fin 12, if ε < coupleVal u q i₁ i₂ j₁ j₂ σ then (1 : ℝ) else 0)) +
  14 * L * ε * (coupleVal u 0 i₁ i₂ j₁ j₂ σ *
    (∑ r : Fin 4, coupleVal u (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ))

private lemma stratum_stein_remainder_bound {m : ℕ} (hm : 2 ≤ m) (u : Fin m → Fin m → ℝ)
    (hu : ∀ i j, 0 ≤ u i j) {M₀ L ε : ℝ} (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) (hε : 0 < ε) :
    stratumCoupledAvg (steinRemainderIntegrand u M₀ L ε) ≤
      384 * M₀ * ((m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
        if ε < u i j then u i j ^ 2 else 0) +
      56 * L * ε * ((m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, u i j ^ 2) := by
  set L_m : ℝ := (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, if ε < u i j then u i j ^ 2 else 0
  set Q_m : ℝ := (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, u i j ^ 2
  set cv := fun k ↦ coupleVal u k
  set ind := fun q i₁ i₂ j₁ j₂ σ ↦ if ε < cv q i₁ i₂ j₁ j₂ σ then (1 : ℝ) else 0
  have htriple : ∀ (r : Fin 4) (q : Fin 12),
      stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦
        cv 0 i₁ i₂ j₁ j₂ σ * cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ * ind q i₁ i₂ j₁ j₂ σ) ≤
      4 * L_m := by
    intro r q; let h_ind : Fin m → Fin m → ℝ := fun i j ↦ if ε < u i j then u i j ^ 2 else 0
    have h1 := stratumCoupledAvg_mono hm fun i₁ i₂ j₁ j₂ σ ↦
      indicator_four_case_bound (ε := ε) (u := cv 0 i₁ i₂ j₁ j₂ σ)
        (v := cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ) (w := cv q i₁ i₂ j₁ j₂ σ)
        (hu _ _) (hu _ _) (hu _ _)
    rw [stratumCoupledAvg_add, stratumCoupledAvg_add, stratumCoupledAvg_const_mul] at h1
    have ha0 : stratumCoupledAvg (coupleVal h_ind 0) = L_m := stratum_coupleVal_avg hm h_ind 0
    have har : stratumCoupledAvg (coupleVal h_ind (Fin.castAdd 8 r)) = L_m :=
      stratum_coupleVal_avg hm h_ind (Fin.castAdd 8 r)
    have haq : stratumCoupledAvg (coupleVal h_ind q) = L_m := stratum_coupleVal_avg hm h_ind q
    change (stratumCoupledAvg fun i₁ i₂ j₁ j₂ σ ↦
        cv 0 i₁ i₂ j₁ j₂ σ * cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ * ind q i₁ i₂ j₁ j₂ σ) ≤
      (stratumCoupledAvg (coupleVal h_ind 0) +
        stratumCoupledAvg (coupleVal h_ind (Fin.castAdd 8 r))) +
      2 * stratumCoupledAvg (coupleVal h_ind q) at h1
    linarith
  have hpair_lip : ∀ r : Fin 4,
      stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦
        cv 0 i₁ i₂ j₁ j₂ σ * cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ) ≤ Q_m := by
    intro r; let h_sq : Fin m → Fin m → ℝ := fun i j ↦ u i j ^ 2
    have h1 :
        stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦
          cv 0 i₁ i₂ j₁ j₂ σ * cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ) ≤
        stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦
          (1 / 2) * (coupleVal h_sq 0 i₁ i₂ j₁ j₂ σ +
            coupleVal h_sq (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ)) :=
      stratumCoupledAvg_mono hm fun i₁ i₂ j₁ j₂ σ ↦ by
        have h := am_gm_nonneg_mul (cv 0 i₁ i₂ j₁ j₂ σ) (cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ)
        dsimp only [cv, coupleVal, h_sq] at h ⊢; linarith
    rw [stratumCoupledAvg_const_mul, stratumCoupledAvg_add] at h1
    have ha0 : stratumCoupledAvg (coupleVal h_sq 0) = Q_m := stratum_coupleVal_avg hm h_sq 0
    have har : stratumCoupledAvg (coupleVal h_sq (Fin.castAdd 8 r)) = Q_m :=
      stratum_coupleVal_avg hm h_sq (Fin.castAdd 8 r)
    linarith
  rw [show steinRemainderIntegrand u M₀ L ε =
    fun i₁ i₂ j₁ j₂ σ ↦
      2 * M₀ * (cv 0 i₁ i₂ j₁ j₂ σ * (∑ r : Fin 4, cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ) *
        ∑ q : Fin 12, ind q i₁ i₂ j₁ j₂ σ) +
      14 * L * ε * (cv 0 i₁ i₂ j₁ j₂ σ * ∑ r : Fin 4, cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ)
    from rfl]
  rw [stratumCoupledAvg_add, stratumCoupledAvg_const_mul, stratumCoupledAvg_const_mul]
  have h1_eq :
      stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦ cv 0 i₁ i₂ j₁ j₂ σ *
        (∑ r : Fin 4, cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ) * ∑ q : Fin 12, ind q i₁ i₂ j₁ j₂ σ) =
      ∑ r : Fin 4, ∑ q : Fin 12, stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦
        cv 0 i₁ i₂ j₁ j₂ σ * cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ * ind q i₁ i₂ j₁ j₂ σ) := by
    have hrew : ∀ i₁ i₂ j₁ j₂ σ,
        cv 0 i₁ i₂ j₁ j₂ σ * (∑ r : Fin 4, cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ) *
          (∑ q : Fin 12, ind q i₁ i₂ j₁ j₂ σ) =
        ∑ r : Fin 4, ∑ q : Fin 12,
          cv 0 i₁ i₂ j₁ j₂ σ * cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ * ind q i₁ i₂ j₁ j₂ σ :=
      fun _ _ _ _ _ ↦ by simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    simp_rw [hrew, stratumCoupledAvg_sum]
  have h2_eq :
      stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦
        cv 0 i₁ i₂ j₁ j₂ σ * ∑ r : Fin 4, cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ) =
      ∑ r : Fin 4, stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦
        cv 0 i₁ i₂ j₁ j₂ σ * cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ) := by
    simp_rw [Finset.mul_sum, stratumCoupledAvg_sum]
  rw [h1_eq, h2_eq]
  have hs1 : (∑ r : Fin 4, ∑ q : Fin 12, stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦
      cv 0 i₁ i₂ j₁ j₂ σ * cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ * ind q i₁ i₂ j₁ j₂ σ)) ≤
      4 * (12 * (4 * L_m)) :=
    (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun q _ ↦ htriple r q).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hs2 : (∑ r : Fin 4, stratumCoupledAvg (fun i₁ i₂ j₁ j₂ σ ↦
      cv 0 i₁ i₂ j₁ j₂ σ * cv (Fin.castAdd 8 r) i₁ i₂ j₁ j₂ σ)) ≤ 4 * Q_m :=
    (Finset.sum_le_sum fun r _ ↦ hpair_lip r).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hb1 : 2 * M₀ * _ ≤ 384 * M₀ * L_m :=
    (mul_le_mul_of_nonneg_left hs1 (mul_nonneg (by norm_num) hM₀)).trans_eq (by ring)
  have hb2 : 14 * L * ε * _ ≤ 56 * L * ε * Q_m :=
    (mul_le_mul_of_nonneg_left hs2
      (mul_nonneg (mul_nonneg (by norm_num) hL) (le_of_lt hε))).trans_eq (by ring)
  linarith

private def idx14To12 (p : Fin 14) : Fin 12 :=
  match p.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6
  | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 2 | _ => 3

private noncomputable def steinDiff {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (g g' : ℝ → ℝ)
    (s : Fin S) (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) : ℝ :=
  g (stratifiedPermStat a (bolthausenStar s i₁ i₂ j₁ j₂ π)) -
    g (stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π)) -
    (stratifiedPermStat a (bolthausenStar s i₁ i₂ j₁ j₂ π) -
      stratifiedPermStat a (bolthausenDagger s i₁ i₂ j₁ j₂ π)) * g' (stratifiedPermStat a π)

private noncomputable def stratumRemSum {S : ℕ} (n : Fin S → ℕ)
    (u : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (M₀ L ε : ℝ) (s : Fin S) : ℝ :=
  ∑ π : StratifiedPerm n, sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
    steinRemainderIntegrand (u s) M₀ L ε i₁ i₂ j₁ j₂ (π s)

private lemma bolthausenTau_apply_mem {m : ℕ} {i₁ i₂ i₃ i₄ x : Fin m}
    (h : i₁ = i₂ ↔ i₃ = i₄) (hx1 : x ≠ i₁) (hx2 : x ≠ i₂) (hx : x = i₃ ∨ x = i₄) :
    bolthausenTau i₁ i₂ i₃ i₄ x = i₁ ∨ bolthausenTau i₁ i₂ i₃ i₄ x = i₂ ∨
      bolthausenTau i₁ i₂ i₃ i₄ x = x := by
  by_cases h12 : i₁ = i₂
  · have h34 : i₃ = i₄ := h.mp h12
    subst h12; subst h34
    rcases hx with rfl | rfl <;> simp
  · have h34 : i₃ ≠ i₄ := fun h' ↦ h12 (h.mpr h')
    simp only [bolthausenTau_def, h12, ↓reduceIte]; split_ifs with h1324 h13
    · rcases h1324 with ⟨rfl, rfl⟩; rcases hx with rfl | rfl <;> exact absurd rfl ‹_›
    · subst h13; rcases hx with rfl | rfl
      · exact absurd rfl hx1
      · simp [Equiv.Perm.mul_apply]
    · rcases hx with rfl | rfl
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        by_cases h24 : i₂ = i₄
        · left; rw [h24, Equiv.swap_apply_right]
        · right; left; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h12) h24
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx2 (Ne.symm h34)]

private lemma stein_coupling_pt_bound {S : ℕ} {n : Fin S → ℕ}
    (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s)
    {a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ} (hσ : 0 < stratifiedArrayVar a)
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    {M₀ L ε : ℝ} (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) (hε : 0 < ε)
    (hbound : ∀ x, |g' x| ≤ M₀) (hlip : ∀ x y, |g' x - g' y| ≤ L * |x - y|)
    (u : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ)
    (hu_def : ∀ s i j, u s i j = (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j|)
    (s : Fin S) (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) :
    couplingWeight i₁ i₂ j₁ j₂ *
      |((∑ s' : Fin S, (n s' : ℝ)) * (Real.sqrt (stratifiedArrayVar a))⁻¹ * a s i₁ j₁ *
          steinDiff a g g' s i₁ i₂ j₁ j₂ π)| ≤
    (∑ s' : Fin S, (n s' : ℝ)) * (couplingWeight i₁ i₂ j₁ j₂ *
      steinRemainderIntegrand (u s) M₀ L ε i₁ i₂ j₁ j₂ (π s)) := by
  have hN_pos : 0 < ∑ s' : Fin S, (n s' : ℝ) := totalSampleSize_pos hS hn
  have hσ_pos : 0 < Real.sqrt (stratifiedArrayVar a) := Real.sqrt_pos.mpr hσ
  have hu_nn : ∀ s i j, 0 ≤ u s i j := fun s i j ↦ by rw [hu_def]; positivity
  by_cases hiff : i₁ = i₂ ↔ j₁ = j₂
  · set N : ℝ := ∑ s' : Fin S, (n s' : ℝ)
    set σinv : ℝ := (Real.sqrt (stratifiedArrayVar a))⁻¹
    set πd := bolthausenDagger s i₁ i₂ j₁ j₂ π
    set πs := bolthausenStar s i₁ i₂ j₁ j₂ π
    set T := stratifiedPermStat a
    set cv := fun k ↦ coupleVal (u s) k i₁ i₂ j₁ j₂ (π s)
    have habs_lhs : |N * σinv * a s i₁ j₁ * steinDiff a g g' s i₁ i₂ j₁ j₂ π| =
        N * (u s i₁ j₁ * |steinDiff a g g' s i₁ i₂ j₁ j₂ π|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hN_pos, abs_of_pos (inv_pos.mpr hσ_pos), hu_def]
      ring
    rw [habs_lhs, ← mul_assoc, mul_comm (couplingWeight i₁ i₂ j₁ j₂), mul_assoc]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (couplingWeight_nonneg (hn s) i₁ i₂ j₁ j₂)) (le_of_lt hN_pos)
    have hmvt := mvt_lipschitz_remainder_bound hg hM₀ hL hbound hlip (T π) (T πd) (T πs)
    set S₄ : ℝ := ∑ r : Fin 4, cv (Fin.castAdd 8 r)
    have hS₄_eq : S₄ = u s i₁ j₁ + u s i₂ j₂ + u s i₁ j₂ + u s i₂ j₁ := by
      simp only [S₄, Fin.sum_univ_four, cv, coupleVal]; rfl
    have hS₄_nn : 0 ≤ S₄ := by
      rw [hS₄_eq]; linarith [hu_nn s i₁ j₁, hu_nn s i₂ j₂, hu_nn s i₁ j₂, hu_nn s i₂ j₁]
    have hdiff4 : |T πs - T πd| ≤ S₄ := by
      rw [stratifiedPermStat_star_sub_dagger_eq a s hiff π, abs_div, abs_of_pos hσ_pos,
        div_eq_inv_mul, hS₄_eq, hu_def, hu_def, hu_def, hu_def]
      have habs : |a s i₁ j₁ + a s i₂ j₂ - a s i₁ j₂ - a s i₂ j₁| ≤
          |a s i₁ j₁| + |a s i₂ j₂| + |a s i₁ j₂| + |a s i₂ j₁| := by
        linarith [abs_sub (a s i₁ j₁ + a s i₂ j₂ - a s i₁ j₂) (a s i₂ j₁),
          abs_sub (a s i₁ j₁ + a s i₂ j₂) (a s i₁ j₂), abs_add_le (a s i₁ j₁) (a s i₂ j₂)]
      exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by ring)
    let i₃ := (π s).symm j₁; let i₄ := (π s).symm j₂
    have hiff' : i₁ = i₂ ↔ i₃ = i₄ := hiff.trans (π s).symm.injective.eq_iff.symm
    have hdag_pi : |T πd - T π| ≤
        u s i₁ j₂ + u s i₂ j₁ + u s i₃ (π s i₁) + u s i₃ (π s i₂) + u s i₄ (π s i₁) +
          u s i₄ (π s i₂) + u s i₁ (π s i₁) + u s i₂ (π s i₂) + u s i₃ j₁ + u s i₄ j₂ := by
      simp only [T, stratifiedPermStat_def, div_eq_inv_mul]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hσ_pos),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      have hrest : (∑ s' ∈ Finset.univ.erase s, ∑ i : Fin (n s'), a s' i (πd s' i)) =
          ∑ s' ∈ Finset.univ.erase s, ∑ i : Fin (n s'), a s' i (π s' i) :=
        Finset.sum_congr rfl fun s' hs' ↦ by simp [πd, Finset.ne_of_mem_erase hs']
      rw [hrest, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      have hsupp : ∀ i : Fin (n s), |a s i (πd s i) - a s i (π s i)| ≤
          (if i = i₁ then |a s i₁ j₂| + |a s i₁ (π s i₁)| else 0) +
          (if i = i₂ then |a s i₂ j₁| + |a s i₂ (π s i₂)| else 0) +
          (if i = i₃ then |a s i₃ (π s i₁)| + |a s i₃ (π s i₂)| + |a s i₃ j₁| else 0) +
          (if i = i₄ then |a s i₄ (π s i₁)| + |a s i₄ (π s i₂)| + |a s i₄ j₂| else 0) := by
        intro i; by_cases h1 : i = i₁
        · have hle : |a s i (πd s i) - a s i (π s i)| ≤ |a s i₁ j₂| + |a s i₁ (π s i₁)| := by
            rw [h1, bolthausenDagger_apply_fst hiff π]; exact abs_sub _ _
          have hnn2 : 0 ≤ (if i = i₂ then |a s i₂ j₁| + |a s i₂ (π s i₂)| else 0) := by
            split_ifs <;> positivity
          have hnn3 :
              0 ≤ (if i = i₃ then |a s i₃ (π s i₁)| + |a s i₃ (π s i₂)| + |a s i₃ j₁| else 0) := by
            split_ifs <;> positivity
          have hnn4 :
              0 ≤ (if i = i₄ then |a s i₄ (π s i₁)| + |a s i₄ (π s i₂)| + |a s i₄ j₂| else 0) := by
            split_ifs <;> positivity
          rw [← h1] at hle hnn3 hnn4 ⊢; simp only [↓reduceIte]; linarith
        · by_cases h2 : i = i₂
          · have hle : |a s i (πd s i) - a s i (π s i)| ≤ |a s i₂ j₁| + |a s i₂ (π s i₂)| := by
              rw [h2, bolthausenDagger_apply_snd hiff π]; exact abs_sub _ _
            have hnn3 : 0 ≤
                (if i = i₃ then |a s i₃ (π s i₁)| + |a s i₃ (π s i₂)| + |a s i₃ j₁| else 0) := by
              split_ifs <;> positivity
            have hnn4 : 0 ≤
                (if i = i₄ then |a s i₄ (π s i₁)| + |a s i₄ (π s i₂)| + |a s i₄ j₂| else 0) := by
              split_ifs <;> positivity
            rw [← h2] at hle hnn3 hnn4 ⊢; simp only [h1, ↓reduceIte, zero_add]; linarith
          · by_cases h34 : i = i₃ ∨ i = i₄
            · have hd : πd s i = π s i₁ ∨ πd s i = π s i₂ ∨ πd s i = π s i := by
                simp only [πd, bolthausenDagger_self, Equiv.Perm.mul_apply]
                rcases bolthausenTau_apply_mem hiff' h1 h2 h34 with ht | ht | ht <;>
                  rw [ht] <;> simp
              have hmem : ∀ j₀, π s i = j₀ → |a s i (πd s i) - a s i (π s i)| ≤
                  |a s i (π s i₁)| + |a s i (π s i₂)| + |a s i j₀| := by
                rintro j₀ rfl; rcases hd with hd | hd | hd <;> rw [hd]
                · linarith [abs_sub (a s i (π s i₁)) (a s i (π s i)), abs_nonneg (a s i (π s i₂))]
                · linarith [abs_sub (a s i (π s i₂)) (a s i (π s i)), abs_nonneg (a s i (π s i₁))]
                · simp only [sub_self, abs_zero]; positivity
              rcases h34 with rfl | rfl
              · have hle := hmem j₁ (Equiv.apply_symm_apply _ _)
                have hnn : 0 ≤ if i₃ = i₄ then
                    |a s i₄ (π s i₁)| + |a s i₄ (π s i₂)| + |a s i₄ j₂| else 0 := by
                  split_ifs <;> positivity
                simp only [h1, h2, ↓reduceIte, zero_add]; linarith
              · have hle := hmem j₂ (Equiv.apply_symm_apply _ _)
                have hnn : 0 ≤ if i₄ = i₃ then
                    |a s i₃ (π s i₁)| + |a s i₃ (π s i₂)| + |a s i₃ j₁| else 0 := by
                  split_ifs <;> positivity
                simp only [h1, h2, ↓reduceIte, zero_add]; linarith
            · push Not at h34
              have hd : πd s i = π s i := by
                simp only [πd, bolthausenDagger_self, Equiv.Perm.mul_apply]
                rw [bolthausenTau_apply_of_ne h1 h2 h34.1 h34.2]
              simp [hd, h1, h2, h34.1, h34.2]
      calc _ ≤ σinv * ∑ i : Fin (n s), |a s i (πd s i) - a s i (π s i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ σinv * ∑ i : Fin (n s),
              ((if i = i₁ then |a s i₁ j₂| + |a s i₁ (π s i₁)| else 0) +
              (if i = i₂ then |a s i₂ j₁| + |a s i₂ (π s i₂)| else 0) +
              (if i = i₃ then |a s i₃ (π s i₁)| + |a s i₃ (π s i₂)| + |a s i₃ j₁| else 0) +
              (if i = i₄ then |a s i₄ (π s i₁)| + |a s i₄ (π s i₂)| + |a s i₄ j₂| else 0)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsupp i) (by positivity)
        _ = _ := by dsimp only [i₃, i₄]; simp [Finset.sum_add_distrib, hu_def]; ring
    set Δ := |T πd - T π| + |T πs - T πd|
    have hΔ_sum : Δ ≤ ∑ p : Fin 14, cv (idx14To12 p) := by
      repeat rw [Fin.sum_univ_succ]
      simp only [Fin.sum_univ_zero, add_zero, Fin.val_succ, Fin.val_zero, idx14To12, cv, coupleVal,
        couplePair]; dsimp only [Δ]; linarith [hdiff4, hdag_pi, hS₄_eq]
    have hu0_nn : 0 ≤ u s i₁ j₁ := hu_nn s i₁ j₁
    simp only [steinRemainderIntegrand]
    have hc0 : cv 0 = u s i₁ j₁ := rfl
    have hq_nn : 0 ≤ ∑ q : Fin 12, if ε < cv q then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hfirst_nn : 0 ≤ 2 * M₀ * (cv 0 * S₄ * ∑ q : Fin 12, if ε < cv q then (1 : ℝ) else 0) := by
      rw [hc0]; positivity
    have hsec_nn : 0 ≤ 14 * L * ε * (cv 0 * S₄) := by rw [hc0]; positivity
    have hbase : u s i₁ j₁ * |steinDiff a g g' s i₁ i₂ j₁ j₂ π| ≤
        u s i₁ j₁ * (min (2 * M₀) (L * Δ) * S₄) :=
      mul_le_mul_of_nonneg_left
        (hmvt.trans (mul_le_mul_of_nonneg_left hdiff4 (le_min (by positivity) (by positivity))))
        hu0_nn
    by_cases hΔ : Δ ≤ 14 * ε
    · have hmin : min (2 * M₀) (L * Δ) ≤ 14 * L * ε :=
        (min_le_right _ _).trans (by have := mul_le_mul_of_nonneg_left hΔ hL; linarith)
      have hstep : u s i₁ j₁ * |steinDiff a g g' s i₁ i₂ j₁ j₂ π| ≤ 14 * L * ε * (cv 0 * S₄) := by
        rw [hc0]; exact (hbase.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hmin hS₄_nn) hu0_nn)).trans_eq (by ring)
      linarith
    · push Not at hΔ
      have hex : ∃ p₀ : Fin 14, ε < cv (idx14To12 p₀) := by
        by_contra hall; push Not at hall
        have hle : (∑ p : Fin 14, cv (idx14To12 p)) ≤ 14 * ε :=
          (Finset.sum_le_sum fun p _ ↦ hall p).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
        linarith
      obtain ⟨p₀, hp₀⟩ := hex
      have hq_ge : (1 : ℝ) ≤ ∑ q : Fin 12, if ε < cv q then (1 : ℝ) else 0 := by
        calc (1 : ℝ) = if ε < cv (idx14To12 p₀) then (1 : ℝ) else 0 := by simp [hp₀]
          _ ≤ _ := Finset.single_le_sum (f := fun q : Fin 12 ↦ if ε < cv q then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (idx14To12 p₀))
      have hstep : u s i₁ j₁ * |steinDiff a g g' s i₁ i₂ j₁ j₂ π| ≤
          2 * M₀ * (cv 0 * S₄ * ∑ q : Fin 12, if ε < cv q then (1 : ℝ) else 0) := by
        rw [hc0]
        calc _ ≤ u s i₁ j₁ * ((2 * M₀) * S₄) :=
              hbase.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (min_le_left _ _) hS₄_nn) hu0_nn)
          _ = 2 * M₀ * (u s i₁ j₁ * S₄) * 1 := by ring
          _ ≤ 2 * M₀ * (u s i₁ j₁ * S₄) * ∑ q : Fin 12, if ε < cv q then (1 : ℝ) else 0 :=
            mul_le_mul_of_nonneg_left hq_ge (by positivity)
          _ = _ := by ring
      linarith
  · simp [couplingWeight_eq_zero_of_not_iff hiff]

private lemma stein_coupling_A3_bound {S : ℕ} {n : Fin S → ℕ}
    (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s)
    {a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ} (hσ : 0 < stratifiedArrayVar a)
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    {M₀ L ε : ℝ} (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) (hε : 0 < ε)
    (hbound : ∀ x, |g' x| ≤ M₀) (hlip : ∀ x y, |g' x - g' y| ≤ L * |x - y|)
    (u : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ)
    (hu_def : ∀ s i j, u s i j = (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j|) :
    |steinCouplingA3 a g g'| ≤ 384 * M₀ * stratifiedLindebergSum a ε + 56 * L * ε := by
  have hN_pos : 0 < ∑ s : Fin S, (n s : ℝ) := totalSampleSize_pos hS hn
  have hN_ne : (∑ s : Fin S, (n s : ℝ)) ≠ 0 := ne_of_gt hN_pos
  have hσ_ne : stratifiedArrayVar a ≠ 0 := ne_of_gt hσ
  have hu_nn : ∀ s i j, 0 ≤ u s i j := fun s i j ↦ by rw [hu_def]; positivity
  simp only [steinCouplingA3, coupledExpectation]
  have hcard_pos : (0 : ℝ) < (Fintype.card (StratifiedPerm n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  change _ * |∑ π, ∑ s, _ * sum4 fun i₁ i₂ j₁ j₂ ↦
    couplingWeight i₁ i₂ j₁ j₂ * (_ * steinDiff a g g' s i₁ i₂ j₁ j₂ π)| ≤ _
  set N : ℝ := ∑ s' : Fin S, (n s' : ℝ)
  have htri :
      |∑ π : StratifiedPerm n, ∑ s : Fin S, ((n s : ℝ) / N) *
        sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
          (N * (Real.sqrt (stratifiedArrayVar a))⁻¹ * a s i₁ j₁ *
            steinDiff a g g' s i₁ i₂ j₁ j₂ π)| ≤
      ∑ s : Fin S, (n s : ℝ) * stratumRemSum n u M₀ L ε s := by
    calc _ ≤ ∑ π : StratifiedPerm n, |∑ s : Fin S, ((n s : ℝ) / N) *
              sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ * _| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ π : StratifiedPerm n, ∑ s : Fin S, ((n s : ℝ) / N) *
            sum4 fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
              |N * (Real.sqrt (stratifiedArrayVar a))⁻¹ * a s i₁ j₁ *
                steinDiff a g g' s i₁ i₂ j₁ j₂ π| := by
        refine Finset.sum_le_sum fun π _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos))]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos))
        refine (abs_sum4_le _).trans (sum4_le_sum4 fun i₁ i₂ j₁ j₂ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (couplingWeight_nonneg (hn s) i₁ i₂ j₁ j₂)]
      _ ≤ ∑ π : StratifiedPerm n, ∑ s : Fin S, ((n s : ℝ) / N) *
            sum4 fun i₁ i₂ j₁ j₂ ↦ N * (couplingWeight i₁ i₂ j₁ j₂ *
              steinRemainderIntegrand (u s) M₀ L ε i₁ i₂ j₁ j₂ (π s)) := by
        refine Finset.sum_le_sum fun π _ ↦ Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos))
        exact sum4_le_sum4 fun i₁ i₂ j₁ j₂ ↦
          stein_coupling_pt_bound hS hn hσ hg hM₀ hL hε hbound hlip u hu_def s i₁ i₂ j₁ j₂ π
      _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [sum4_mul_left, ← Finset.mul_sum]
        rw [← mul_assoc, div_mul_cancel₀ (n s : ℝ) hN_ne]; rfl
  have hs_split : ∀ s : Fin S,
      (Fintype.card (StratifiedPerm n) : ℝ)⁻¹ * stratumRemSum n u M₀ L ε s =
      stratumCoupledAvg (steinRemainderIntegrand (u s) M₀ L ε) := by
    intro s; simp only [stratumRemSum]; rw [sum_stratifiedPerm_split n s]
    have hpi_s : ∀ (σ : Equiv.Perm (Fin (n s))) (π' : OtherPerms n s),
        splitPerm n s σ π' s = σ := fun _ _ ↦ by simp [splitPerm, Equiv.piSplitAt_symm_apply]
    simp_rw [hpi_s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard_prod : (Fintype.card (StratifiedPerm n) : ℝ) =
        (Fintype.card (Equiv.Perm (Fin (n s))) : ℝ) * (Fintype.card (OtherPerms n s) : ℝ) := by
      have hc := Fintype.card_congr (Equiv.piSplitAt s (fun s' ↦ Equiv.Perm (Fin (n s'))))
      rw [Fintype.card_prod] at hc; exact_mod_cast hc
    have hrest_ne : (Fintype.card (OtherPerms n s) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [stratumCoupledAvg]; rw [hcard_prod]; field_simp
  have husq : ∀ s i j, u s i j ^ 2 = (stratifiedArrayVar a)⁻¹ * a s i j ^ 2 := fun s i j ↦ by
    rw [hu_def, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hσ), sq_abs]
  set sLind := fun s : Fin S ↦ (stratifiedArrayVar a)⁻¹ *
    ((n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), if ε < u s i j then a s i j ^ 2 else 0)
  set sVar := fun s : Fin S ↦ (stratifiedArrayVar a)⁻¹ *
    (((n s : ℝ) - 1)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), a s i j ^ 2)
  have hterm : ∀ s : Fin S,
      (Fintype.card (StratifiedPerm n) : ℝ)⁻¹ * ((n s : ℝ) * stratumRemSum n u M₀ L ε s) ≤
      384 * M₀ * sLind s + 56 * L * ε * sVar s := by
    intro s
    have hns_pos : (0 : ℝ) < (n s : ℝ) := by
      have : 2 ≤ n s := hn s; exact_mod_cast (by omega : 0 < n s)
    have hns2 : (2 : ℝ) ≤ (n s : ℝ) := by exact_mod_cast hn s
    have hns1_pos : (0 : ℝ) < (n s : ℝ) - 1 := by linarith
    have hrear :
        (Fintype.card (StratifiedPerm n) : ℝ)⁻¹ * ((n s : ℝ) * stratumRemSum n u M₀ L ε s) =
        (n s : ℝ) * stratumCoupledAvg (steinRemainderIntegrand (u s) M₀ L ε) := by
      rw [← hs_split s]; ring
    rw [hrear]; have hsb := stratum_stein_remainder_bound (hn s) (u s) (hu_nn s) hM₀ hL hε
    have hns_mul :
        (n s : ℝ) *
          (384 * M₀ * ((n s : ℝ)⁻¹ ^ 2 * ∑ i : Fin (n s), ∑ j : Fin (n s),
            if ε < u s i j then u s i j ^ 2 else 0) +
           56 * L * ε * ((n s : ℝ)⁻¹ ^ 2 * ∑ i : Fin (n s), ∑ j : Fin (n s), u s i j ^ 2)) =
        384 * M₀ * sLind s + 56 * L * ε * ((stratifiedArrayVar a)⁻¹ *
          ((n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), a s i j ^ 2)) := by
      have h1 : ∀ i j, (if ε < u s i j then u s i j ^ 2 else 0) =
          (stratifiedArrayVar a)⁻¹ * (if ε < u s i j then a s i j ^ 2 else 0) := fun i j ↦ by
        split_ifs <;> [exact husq s i j; simp]
      dsimp only [sLind]; simp_rw [h1, husq, ← Finset.mul_sum]; field_simp
    have hinv_le : (n s : ℝ)⁻¹ ≤ ((n s : ℝ) - 1)⁻¹ := inv_anti₀ hns1_pos (by linarith)
    have hsum_nn : 0 ≤ ∑ i : Fin (n s), ∑ j : Fin (n s), a s i j ^ 2 := by positivity
    calc _ ≤ (n s : ℝ) *
            (384 * M₀ * ((n s : ℝ)⁻¹ ^ 2 * ∑ i : Fin (n s), ∑ j : Fin (n s),
              if ε < u s i j then u s i j ^ 2 else 0) +
             56 * L * ε * ((n s : ℝ)⁻¹ ^ 2 * ∑ i : Fin (n s), ∑ j : Fin (n s), u s i j ^ 2)) :=
        mul_le_mul_of_nonneg_left hsb (le_of_lt hns_pos)
      _ = _ := hns_mul
      _ ≤ 384 * M₀ * sLind s + 56 * L * ε * sVar s :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hinv_le hsum_nn) (inv_nonneg.mpr (le_of_lt hσ)))
          (mul_nonneg (mul_nonneg (by norm_num) hL) (le_of_lt hε)))
  calc _ ≤ (Fintype.card (StratifiedPerm n) : ℝ)⁻¹ *
          ∑ s : Fin S, (n s : ℝ) * stratumRemSum n u M₀ L ε s :=
      mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt hcard_pos))
    _ = ∑ s : Fin S, (Fintype.card (StratifiedPerm n) : ℝ)⁻¹ *
          ((n s : ℝ) * stratumRemSum n u M₀ L ε s) := Finset.mul_sum _ _ _
    _ ≤ ∑ s : Fin S, (384 * M₀ * sLind s + 56 * L * ε * sVar s) :=
      Finset.sum_le_sum fun s _ ↦ hterm s
    _ = 384 * M₀ * stratifiedLindebergSum a ε +
          56 * L * ε * ((stratifiedArrayVar a)⁻¹ * stratifiedArrayVar a) := by
      rw [Finset.sum_add_distrib, stratifiedLindebergSum_def]
      simp_rw [← Finset.mul_sum, sLind, sVar, hu_def, Finset.mul_sum]
      congr 1; simp_rw [← Finset.mul_sum]; rw [stratifiedArrayVar_def]
    _ = 384 * M₀ * stratifiedLindebergSum a ε + 56 * L * ε := by
      rw [inv_mul_cancel₀ hσ_ne, mul_one]

/-- Quantitative finite-sample Stein coupling remainder bound (Appendix A Step 2, Eqs. A.17–A.27):
for `S ≥ 1`, `∀ s, 2 ≤ n s`, doubly centered `a` with `0 < stratifiedArrayVar a`, any
differentiable `g` with `|g' x| ≤ M₀` and `L`-Lipschitz `g'`, and any `ε > 0`,
`|E[g'(T^π) - T^π g(T^π)]| ≤ 384 * M₀ * stratifiedLindebergSum a ε + 56 * L * ε`. -/
theorem stein_coupling_bound {S : ℕ} {n : Fin S → ℕ}
    (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s)
    {a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ}
    (hcent : IsCenteredStratifiedArray a) (hσ : 0 < stratifiedArrayVar a)
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    {M₀ L ε : ℝ} (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) (hε : 0 < ε)
    (hbound : ∀ x, |g' x| ≤ M₀) (hlip : ∀ x y, |g' x - g' y| ≤ L * |x - y|) :
    |∫ π, (g' (stratifiedPermStat a π) - stratifiedPermStat a π * g (stratifiedPermStat a π))
      ∂(uniformStratifiedPermMeasure n)| ≤
      384 * M₀ * stratifiedLindebergSum a ε + 56 * L * ε := by
  have hint :
      (∫ π, (g' (stratifiedPermStat a π) - stratifiedPermStat a π * g (stratifiedPermStat a π))
        ∂(uniformStratifiedPermMeasure n)) =
      (∫ π, g' (stratifiedPermStat a π) ∂(uniformStratifiedPermMeasure n)) -
        (∫ π, stratifiedPermStat a π * g (stratifiedPermStat a π)
          ∂(uniformStratifiedPermMeasure n)) :=
    integral_sub .of_finite .of_finite
  have hdecomp :
      (∫ π, stratifiedPermStat a π * g (stratifiedPermStat a π)
        ∂(uniformStratifiedPermMeasure n)) =
      steinCouplingA1 a g + steinCouplingA2 a g' + steinCouplingA3 a g g' := by
    rw [stein_coupling_identity_E_T_g hS hn a g]
    simp only [steinCouplingA1, steinCouplingA2, steinCouplingA3, coupledExpectation]
    rw [← mul_add, ← mul_add]; congr 1; simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← mul_add, ← mul_add]; congr 1; simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← mul_add, ← mul_add]; congr 1; ring
  have hA1 : steinCouplingA1 a g = 0 := stein_coupling_A1_eq_zero hS hn hcent g
  have hA2 : steinCouplingA2 a g' =
      ∫ π, g' (stratifiedPermStat a π) ∂(uniformStratifiedPermMeasure n) :=
    stein_coupling_A2_eq hS hn hcent hσ g'
  have hdiff_eq :
      (∫ π, (g' (stratifiedPermStat a π) - stratifiedPermStat a π * g (stratifiedPermStat a π))
        ∂(uniformStratifiedPermMeasure n)) = -steinCouplingA3 a g g' := by
    rw [hint, hdecomp, ← hA2, hA1]; ring
  rw [hdiff_eq, abs_neg]
  exact stein_coupling_A3_bound hS hn hσ hg hM₀ hL hε hbound hlip
    (u := fun s i j ↦ (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j|) (fun _ _ _ ↦ rfl)

end Papers.arxiv_2402_14764
