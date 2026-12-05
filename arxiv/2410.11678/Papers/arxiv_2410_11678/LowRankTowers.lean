module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v1), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11678.LowRankOps

/-!
# Maxwell Non-Fractonicity and Low-Rank Multipole Moment Towers

This module formalizes the non-fractonicity of Maxwell's divergence Gauss law and the explicit
infinite multipole moment towers for the nine non-Maxwell $\mathrm{SO}(d)$-irreducible low-rank
operators of Section 4.3 (`Table 2` / `\label{table:low_rank}`) of Erica Bertolini and Hyungrok
Kim, *"Strings as Hyper-Fractons"* (`arXiv:2410.11678v1`), proved under standard Lean axioms:

* `Papers.arxiv_2410_11678.lowRank_table2_vectorDiv_nonFractonic` and
  `isNonFractonic_maxwellKernel`: proof that `maxwellKernel d` ($\partial_i E^i = \rho$) admits
  no nonzero conserved multipole moment projector of order $l \ge 1$ and is therefore
  `IsNonFractonic`.
* `Papers.arxiv_2410_11678.lowRank_table2_hyperFractonic_towers`: explicit conserved multipole
  moment towers of every degree $l \ge 0$ for all nine non-Maxwell low-rank differential operators
  in spatial dimension $d \ge 3$.
* `Papers.arxiv_2410_11678.iteratedPartial_fin1`, `iteratedPartial_fin2`, and
  `harmonic_rename_castLE_props`: low-order iterated derivative identities and $(d-1)$-to-$d$
  harmonic polynomial lifting lemmas.

## Source correspondence

* Section 4.3 (`forme-frattoniche2.tex`, lines 432–469): non-fractonicity of $\partial_i E^i =
  \rho$ and infinite conserved
  moment towers for the remaining nine operators.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 2. Non-fractonicity of Maxwell divergence and hyper-fractonicity moment towers -/

/-- Rank-$1$ iterated spatial partial derivative $\partial_{i_0} f$. -/
lemma iteratedPartial_fin1 {d : ℕ} (idx : Fin 1 → Fin d) (f : Space d → ℝ) (x : Space d) :
    iteratedPartial d idx f x = partialDeriv d (idx 0) f x := by
  rw [iteratedPartial_succ, iteratedPartial_zero]

/-- Rank-$2$ iterated spatial partial derivative $\partial_{i_0} \partial_{i_1} f$. -/
lemma iteratedPartial_fin2 {d : ℕ} (idx : Fin 2 → Fin d) (f : Space d → ℝ) (x : Space d) :
    iteratedPartial d idx f x = partialDeriv d (idx 0) (partialDeriv d (idx 1) f) x := by
  rw [iteratedPartial_succ, iteratedPartial_succ, iteratedPartial_zero]; rfl

/-- Any symmetric projector $P \in \square^{\odot(1+m)}$ of degree $1 + m \ge 1$ annihilating
$\mathrm{im}(Z)$ for `maxwellKernel d` vanishes identically. -/
theorem lowRank_table2_vectorDiv_nonFractonic {d m : ℕ}
    (P : (Fin (1 + m) → Fin d) → Fin 1 → ℝ)
    (hP_sym : (fun j ↦ P j 0) ∈ symTensor d (1 + m))
    (hZ : AnnihilatesImageZ (maxwellKernel d) P) :
    ∀ j : Fin (1 + m) → Fin d, P j 0 = 0 := by
  classical
  intro j
  let jTail : Fin m → Fin d := fun s ↦ j (Fin.natAdd 1 s)
  have h1 := (annihilatesImageZ_iff.1 hZ) (Pi.single (j 0) 1) (symKroneckerDelta d m jTail)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, contractionMapZ_apply,
    maxwellKernel_apply, Pi.single_apply, mul_ite, mul_one, mul_zero] at h1
  have hred :
      (∑ w : Fin (1 + m) → Fin d,
        P w 0 *
          ∑ A : Fin d, ∑ idx : Fin 1 → Fin d,
            (if A = j 0 then if idx 0 = A then (1 : ℝ) else 0 else 0) *
              symProdTensor (symKroneckerDelta d 1 idx) (symKroneckerDelta d m jTail) w) =
      ∑ w : Fin (1 + m) → Fin d,
        P w 0 * symProdTensor (symKroneckerDelta d 1 (fun _ ↦ j 0))
          (symKroneckerDelta d m jTail) w := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single (j 0)]
    · rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ j 0)]
      · simp
      · intro idx _ hidx
        have h0 : idx 0 ≠ j 0 := fun h ↦ hidx (funext fun r ↦ by fin_cases r; exact h)
        simp [h0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro A _ hA; exact Finset.sum_eq_zero fun idx _ ↦ by simp [hA]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h1' := hred.symm.trans h1
  let F : Tensor d (1 + m) := fun w ↦
    symKroneckerDelta d 1 (fun _ ↦ j 0) (fun r : Fin 1 ↦ w (Fin.castAdd m r)) *
      symKroneckerDelta d m jTail (fun s : Fin m ↦ w (Fin.natAdd 1 s))
  have hsym_drop :
      (∑ w : Fin (1 + m) → Fin d,
        P w 0 * symProdTensor (symKroneckerDelta d 1 (fun _ ↦ j 0))
          (symKroneckerDelta d m jTail) w) =
      ∑ w : Fin (1 + m) → Fin d, P w 0 * F w := by
    simp only [symProdTensor_apply]
    have hpull1 : ∀ w : Fin (1 + m) → Fin d,
        P w 0 * (((Nat.factorial (1 + m) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (1 + m)), F (w ∘ σ)) =
          ((Nat.factorial (1 + m) : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin (1 + m)), P w 0 * F (w ∘ σ) := by
      intro w
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
    have hsum_eq :
        (∑ w : Fin (1 + m) → Fin d,
          P w 0 * (((Nat.factorial (1 + m) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (1 + m)), F (w ∘ σ))) =
        ((Nat.factorial (1 + m) : ℝ))⁻¹ *
          ∑ w : Fin (1 + m) → Fin d, ∑ σ : Equiv.Perm (Fin (1 + m)), P w 0 * F (w ∘ σ) := by
      simp_rw [hpull1]; rw [← Finset.mul_sum]
    rw [hsum_eq, Finset.sum_comm]
    have hσ : ∀ σ : Equiv.Perm (Fin (1 + m)),
        (∑ w : Fin (1 + m) → Fin d, P w 0 * F (w ∘ σ)) =
          ∑ w : Fin (1 + m) → Fin d, P w 0 * F w := fun σ ↦ by
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _ fun w ↦ ?_
      have harg : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) w = w ∘ σ := by ext r; rfl
      have hP : P (w ∘ σ) 0 = P w 0 := hP_sym σ w
      rw [harg, hP]
    simp_rw [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (Nat.factorial (1 + m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (1 + m))
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rw [hsym_drop] at h1'
  have hρ_drop :
      (∑ w : Fin (1 + m) → Fin d, P w 0 * F w) =
      ∑ w : Fin (1 + m) → Fin d,
        P w 0 * ((if j 0 = w (Fin.castAdd m 0) then (1 : ℝ) else 0) *
          (∏ s : Fin m, if jTail s = w (Fin.natAdd 1 s) then (1 : ℝ) else 0)) := by
    simp only [F, symKroneckerDelta_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.prod_singleton, Nat.factorial_one, Nat.cast_one, inv_one,
      one_mul]
    have hpull : ∀ w : Fin (1 + m) → Fin d,
        P w 0 *
            ((if j 0 = w (Fin.castAdd m 0) then (1 : ℝ) else 0) *
              (((Nat.factorial m : ℝ))⁻¹ *
                ∑ ρ : Equiv.Perm (Fin m),
                  ∏ s : Fin m, if jTail s = w (Fin.natAdd 1 (ρ s)) then (1 : ℝ) else 0)) =
          ((Nat.factorial m : ℝ))⁻¹ *
            ∑ ρ : Equiv.Perm (Fin m),
              P w 0 * ((if j 0 = w (Fin.castAdd m 0) then (1 : ℝ) else 0) *
                ∏ s : Fin m, if jTail s = w (Fin.natAdd 1 (ρ s)) then (1 : ℝ) else 0) := by
      intro w
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ ↦ by ring
    have hsum_eq :
        (∑ w : Fin (1 + m) → Fin d,
          P w 0 *
            ((if j 0 = w (Fin.castAdd m 0) then (1 : ℝ) else 0) *
              (((Nat.factorial m : ℝ))⁻¹ *
                ∑ ρ : Equiv.Perm (Fin m),
                  ∏ s : Fin m, if jTail s = w (Fin.natAdd 1 (ρ s)) then (1 : ℝ) else 0))) =
        ((Nat.factorial m : ℝ))⁻¹ *
          ∑ w : Fin (1 + m) → Fin d, ∑ ρ : Equiv.Perm (Fin m),
            P w 0 * ((if j 0 = w (Fin.castAdd m 0) then (1 : ℝ) else 0) *
              ∏ s : Fin m, if jTail s = w (Fin.natAdd 1 (ρ s)) then (1 : ℝ) else 0) := by
      simp_rw [hpull]; rw [← Finset.mul_sum]
    change (∑ w : Fin (1 + m) → Fin d,
        P w 0 *
          ((if j 0 = w (Fin.castAdd m 0) then (1 : ℝ) else 0) *
            (((Nat.factorial m : ℝ))⁻¹ *
              ∑ ρ : Equiv.Perm (Fin m),
                ∏ s : Fin m, if jTail s = w (Fin.natAdd 1 (ρ s)) then (1 : ℝ) else 0))) = _
    rw [hsum_eq, Finset.sum_comm]
    have hρ_each : ∀ ρ : Equiv.Perm (Fin m),
        (∑ w : Fin (1 + m) → Fin d,
          P w 0 * ((if j 0 = w (Fin.castAdd m 0) then (1 : ℝ) else 0) *
            ∏ s : Fin m, if jTail s = w (Fin.natAdd 1 (ρ s)) then (1 : ℝ) else 0)) =
        ∑ w : Fin (1 + m) → Fin d,
          P w 0 * ((if j 0 = w (Fin.castAdd m 0) then (1 : ℝ) else 0) *
            ∏ s : Fin m, if jTail s = w (Fin.natAdd 1 s) then (1 : ℝ) else 0) := fun ρ ↦ by
      let ρ' : Equiv.Perm (Fin (1 + m)) :=
        Equiv.permCongr finSumFinEquiv ((Equiv.refl (Fin 1)).sumCongr ρ)
      refine Fintype.sum_equiv (Equiv.arrowCongr ρ'.symm (Equiv.refl (Fin d))) _ _ fun w ↦ ?_
      have hc : w (ρ' (Fin.castAdd m 0)) = w (Fin.castAdd m 0) := by
        simp [ρ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
      have hn : ∀ s : Fin m, w (ρ' (Fin.natAdd 1 s)) = w (Fin.natAdd 1 (ρ s)) := by
        intro s; simp [ρ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
      have harg : (Equiv.arrowCongr ρ'.symm (Equiv.refl (Fin d))) w = w ∘ ρ' := by ext r; rfl
      have hP : P (w ∘ ρ') 0 = P w 0 := hP_sym ρ' w
      rw [harg, hP]
      simp_rw [Function.comp_apply, hc, hn]
    simp_rw [hρ_each, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rw [hρ_drop, Finset.sum_eq_single j] at h1'
  · have hc0 : Fin.castAdd m (0 : Fin 1) = (0 : Fin (1 + m)) := rfl
    simpa only [jTail, hc0, ↓reduceIte, Finset.prod_const_one, mul_one] using h1'
  · intro w _ hwj
    by_cases h0 : j 0 = w (Fin.castAdd m 0)
    · have hs : ¬ ∀ s : Fin m, jTail s = w (Fin.natAdd 1 s) := by
        intro hall
        apply hwj
        refine funext fun z ↦ ?_
        rcases finSumFinEquiv.surjective z with ⟨r | s, rfl⟩
        · have hr : r = 0 := Subsingleton.elim _ _
          subst hr; exact h0.symm
        · exact (hall s).symm
      rcases Classical.not_forall.1 hs with ⟨s₀, hs₀⟩
      have hprod0 :
          (∏ s : Fin m, if jTail s = w (Fin.natAdd 1 s) then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s₀) (ite_eq_right_iff.2 fun h ↦ absurd h hs₀)
      simp [hprod0]
    · simp [h0]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- The Maxwell divergence Gauss law `maxwellKernel d` ($\partial_i E^i = \rho$) is non-fractonic
(`IsNonFractonic`) in every spatial dimension $d$. -/
theorem isNonFractonic_maxwellKernel {d : ℕ} : IsNonFractonic (maxwellKernel d) := by
  rw [isNonFractonic_iff]
  intro l hl
  obtain ⟨m, rfl⟩ : ∃ m, l = 1 + m := ⟨l - 1, by omega⟩
  intro P hP
  rcases (isConservedMomentProjector_add_iff_annihilatesImageZ (maxwellKernel d) P).1 hP with
    ⟨hP_sym, ⟨j₀, a₀, hne⟩, hZ⟩
  have ha₀ : a₀ = 0 := Subsingleton.elim _ _
  subst ha₀
  exact hne (lowRank_table2_vectorDiv_nonFractonic P (hP_sym 0) hZ j₀)

private lemma integral_harmonic_mul_laplacianField_eq_zero {d l : ℕ}
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (F : Space d → ℝ) (hF_cd : ContDiff ℝ 2 F) (hF_supp : HasCompactSupport F) :
    (∫ x : Space d, polyToField H x * laplacianField d F x) = 0 := by
  have h := isHyperFractonic_of_laplacian_factor (d := d) (m := 1) (r := 0) (nR := 1) (nS := 1)
    le_rfl (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ rfl) 0 l hH (fun x _ ↦ F x)
    (fun _ ↦ hF_cd) (fun _ ↦ hF_supp)
  simpa [Finset.univ_unique] using h

/-- Lifting a degree-$m$ harmonic polynomial from $\mathbb{R}^{d-1}$ to $\mathbb{R}^d$ via
`Fin.castLE` preserves membership in `MvPolynomial.harmonicSubmodule` and annihilates the last
coordinate partial derivative $\partial_{d-1}$. -/
lemma harmonic_rename_castLE_props {d m : ℕ} (hd : 1 ≤ d)
    {H : MvPolynomial (Fin (d - 1)) ℝ}
    (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin (d - 1)) ℝ m) :
    let f : Fin (d - 1) → Fin d := fun r ↦ r.castLE (by omega)
    let Hlift : MvPolynomial (Fin d) ℝ := MvPolynomial.rename f H
    Hlift ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m ∧
      MvPolynomial.pderiv ⟨d - 1, by omega⟩ Hlift = 0 := by
  let f : Fin (d - 1) → Fin d := fun r ↦ r.castLE (by omega)
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Fin.ext (by simpa [f] using congrArg Fin.val h)
  have hpderiv_rename : ∀ (k : Fin d) (Q : MvPolynomial (Fin (d - 1)) ℝ),
      MvPolynomial.pderiv k (MvPolynomial.rename f Q) =
        ∑ r : Fin (d - 1),
          (if f r = k then (1 : MvPolynomial (Fin d) ℝ) else 0) *
            MvPolynomial.rename f (MvPolynomial.pderiv r Q) := by
    intro k Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add, Finset.sum_add_distrib]
    | mul_X P r ih =>
      simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        Pi.single_apply, ih]
      have hsplit :
          (∑ s : Fin (d - 1),
            (if f s = k then (1 : MvPolynomial (Fin d) ℝ) else 0) *
              MvPolynomial.rename f (MvPolynomial.pderiv s P * MvPolynomial.X r +
                P * if r = s then (1 : MvPolynomial (Fin (d - 1)) ℝ) else 0)) =
          (∑ s : Fin (d - 1),
            (if f s = k then (1 : MvPolynomial (Fin d) ℝ) else 0) *
              MvPolynomial.rename f (MvPolynomial.pderiv s P) * MvPolynomial.X (f r)) +
          ∑ s : Fin (d - 1),
            (if f s = k then (1 : MvPolynomial (Fin d) ℝ) else 0) *
              (MvPolynomial.rename f P * if r = s then (1 : MvPolynomial (Fin d) ℝ) else 0) := by
        simp only [map_add, map_mul, MvPolynomial.rename_X, apply_ite (MvPolynomial.rename f),
          map_one, map_zero, mul_add, Finset.sum_add_distrib, mul_assoc]
      rw [hsplit]
      congr 1
      · rw [Finset.sum_mul]
      · rw [Finset.sum_eq_single r]
        · simp [mul_comm]
        · intro s _ hsr; simp [hsr.symm]
        · intro hr; exact absurd (Finset.mem_univ r) hr
  let idxLast : Fin d := ⟨d - 1, by omega⟩
  let Hlift : MvPolynomial (Fin d) ℝ := MvPolynomial.rename f H
  have hHlift_last : MvPolynomial.pderiv idxLast Hlift = 0 := by
    dsimp only [Hlift]
    rw [hpderiv_rename]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr : (r : ℕ) < d - 1 := r.2
    have hne : f r ≠ idxLast := fun heq ↦ by
      have hv : (r : ℕ) = d - 1 := by simpa [f, idxLast] using congrArg Fin.val heq
      omega
    simp [hne]
  have hhom : H.IsHomogeneous m := (MvPolynomial.mem_harmonicSubmodule_iff.1 hH).1
  have hlap : MvPolynomial.laplacian H = 0 := (MvPolynomial.mem_harmonicSubmodule_iff.1 hH).2
  refine ⟨?_, hHlift_last⟩
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨MvPolynomial.IsHomogeneous.rename_isHomogeneous hhom, ?_⟩
  let ed : Fin ((d - 1) + 1) ≃ Fin d := finCongr (by omega)
  rw [MvPolynomial.laplacian_apply, ← ed.sum_comp, Fin.sum_univ_castSucc]
  have hlast_eq : ed (Fin.last (d - 1)) = idxLast := by ext; simp [ed, idxLast]
  have hcast_eq : ∀ r : Fin (d - 1), ed r.castSucc = f r := fun _ ↦ by ext; rfl
  rw [hlast_eq, hHlift_last, map_zero, add_zero]
  have hterm : ∀ r : Fin (d - 1),
      MvPolynomial.pderiv (ed r.castSucc) (MvPolynomial.pderiv (ed r.castSucc) Hlift) =
        MvPolynomial.rename f (MvPolynomial.pderiv r (MvPolynomial.pderiv r H)) := by
    intro r
    rw [hcast_eq r]
    have h1 : MvPolynomial.pderiv (f r) Hlift =
        MvPolynomial.rename f (MvPolynomial.pderiv r H) := by
      dsimp only [Hlift]
      rw [hpderiv_rename, Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [show f s ≠ f r from fun h ↦ hsr (hf_inj h)]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [h1, hpderiv_rename, Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [show f s ≠ f r from fun h ↦ hsr (hf_inj h)]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hsum :
      (∑ i : Fin (d - 1),
        MvPolynomial.pderiv (ed i.castSucc) (MvPolynomial.pderiv (ed i.castSucc) Hlift)) =
      ∑ i : Fin (d - 1),
        MvPolynomial.rename f (MvPolynomial.pderiv i (MvPolynomial.pderiv i H)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum, ← map_sum, ← MvPolynomial.laplacian_apply, hlap, map_zero]

/-- Explicit infinite towers of conserved multipole moments (of every degree $l$) for all nine
non-Maxwell irreducible low-rank Gauss-law operators on compactly supported smooth fields in
dimension $d \ge 3$. -/
theorem lowRank_table2_hyperFractonic_towers {d : ℕ} (hd : 3 ≤ d) (l : ℕ) :
    (∀ (a b : Fin d), a ≠ b → ∀ (E : Space d → ℝ),
      ContDiff ℝ 1 E → HasCompactSupport E →
      (∫ x : Space d, (x.ofLp a) ^ l * lowRankOp_scalarGrad d E x b) = 0) ∧
    (∀ {H : MvPolynomial (Fin d) ℝ}, H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l →
      ∀ (E : Space d → ℝ), ContDiff ℝ 2 E → HasCompactSupport E →
      (∫ x : Space d, polyToField H x * lowRankOp_scalarLaplacian d E x) = 0) ∧
    (∀ (a b : Fin d), a ≠ b → ∀ (E : Space d → ℝ),
      ContDiff ℝ 2 E → HasCompactSupport E →
      (∫ x : Space d, (x.ofLp a) ^ l * lowRankOp_scalarTracelessHessian d E x ![a, b]) = 0) ∧
    (∀ {H : MvPolynomial (Fin (d - 1)) ℝ},
      H ∈ MvPolynomial.harmonicSubmodule (Fin (d - 1)) ℝ (l + 1) →
      ∀ (E : Space d → Fin d → ℝ),
      (∀ j : Fin d, ContDiff ℝ 1 (fun x ↦ E x j)) →
      (∀ j : Fin d, HasCompactSupport (fun x ↦ E x j)) →
      (∫ x : Space d,
        ∑ i : Fin d,
          partialDeriv d i
            (polyToField (MvPolynomial.rename (fun r : Fin (d - 1) ↦ r.castLE (by omega)) H)) x *
            lowRankOp_vectorCurl d E x ![i, ⟨d - 1, by omega⟩]) = 0) ∧
    (∀ (a b c : Fin d), a ≠ b → a ≠ c → b ≠ c → ∀ (E : Space d → Fin d → ℝ),
      (∀ j : Fin d, ContDiff ℝ 1 (fun x ↦ E x j)) →
      (∀ j : Fin d, HasCompactSupport (fun x ↦ E x j)) →
      (∫ x : Space d, (x.ofLp c) ^ l * lowRankOp_vectorTracelessSym d E x ![a, b]) = 0) ∧
    (∀ (a : Fin d) {H : MvPolynomial (Fin d) ℝ}, H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l →
      ∀ (E : Space d → Fin d → ℝ),
      ContDiff ℝ 2 (fun x ↦ E x a) → HasCompactSupport (fun x ↦ E x a) →
      (∫ x : Space d, polyToField H x * lowRankOp_vectorLaplacian d E x a) = 0) ∧
    (∀ {H : MvPolynomial (Fin (d - 1)) ℝ},
      H ∈ MvPolynomial.harmonicSubmodule (Fin (d - 1)) ℝ l →
      ∀ (E : Space d → Fin d → ℝ),
      (∀ j : Fin d, ContDiff ℝ 2 (fun x ↦ E x j)) →
      (∀ j : Fin d, HasCompactSupport (fun x ↦ E x j)) →
      (∫ x : Space d,
        MvPolynomial.eval
            (fun r : Fin (d - 1) ↦ x.ofLp (r.castLE (by omega))) H *
          lowRankOp_vectorTracelessDiv d E x ⟨d - 1, by omega⟩) = 0) ∧
    (∀ (a b c : Fin d), a ≠ b → a ≠ c → b ≠ c → ∀ (E : Space d → Fin d → ℝ),
      (∀ j : Fin d, ContDiff ℝ 2 (fun x ↦ E x j)) →
      (∀ j : Fin d, HasCompactSupport (fun x ↦ E x j)) →
      (∫ x : Space d, (x.ofLp c) ^ l * lowRankOp_vectorTracelessSym2 d E x ![a, b, c]) = 0) ∧
    (∀ (a b c : Fin d), a ≠ b → a ≠ c → b ≠ c → ∀ (E : Space d → Fin d → ℝ),
      (∀ j : Fin d, ContDiff ℝ 2 (fun x ↦ E x j)) →
      (∀ j : Fin d, HasCompactSupport (fun x ↦ E x j)) →
      (∫ x : Space d, (x.ofLp c) ^ l * lowRankOp_vectorHook d E x ![a, b, c]) = 0) := by
  have : NeZero d := ⟨by omega⟩
  let IZ : (Space d → ℝ) → Prop := fun g ↦ MeasureTheory.Integrable g ∧ ((∫ x, g x) = 0)
  have hIZ_add : ∀ {g₁ g₂ : Space d → ℝ}, IZ g₁ → IZ g₂ → IZ (fun x ↦ g₁ x + g₂ x) :=
    fun ⟨hi₁, hz₁⟩ ⟨hi₂, hz₂⟩ ↦
      ⟨hi₁.add hi₂, by rw [MeasureTheory.integral_add hi₁ hi₂, hz₁, hz₂, add_zero]⟩
  have hIZ_sub : ∀ {g₁ g₂ : Space d → ℝ}, IZ g₁ → IZ g₂ → IZ (fun x ↦ g₁ x - g₂ x) :=
    fun ⟨hi₁, hz₁⟩ ⟨hi₂, hz₂⟩ ↦
      ⟨hi₁.sub hi₂, by rw [MeasureTheory.integral_sub hi₁ hi₂, hz₁, hz₂, sub_zero]⟩
  have hIZ_mul : ∀ (r : ℝ) {g : Space d → ℝ}, IZ g → IZ (fun x ↦ r * g x) :=
    fun r g ⟨hi, hz⟩ ↦ ⟨hi.const_mul r, by rw [MeasureTheory.integral_const_mul, hz, mul_zero]⟩
  have hIZ_congr : ∀ {g₁ g₂ : Space d → ℝ}, IZ g₁ → (∀ x, g₂ x = g₁ x) → (∫ x, g₂ x) = 0 :=
    fun ⟨_, hz⟩ h ↦ by simp_rw [h]; exact hz
  have hp0 : ∀ (a b : Fin d), a ≠ b → ∀ m : ℕ,
      MvPolynomial.pderiv b ((MvPolynomial.X (R := ℝ) a) ^ m) = 0 := by
    intro a b hab m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hab]
      simp
  have hIZ_pow1 : ∀ (c u : Fin d), u ≠ c → ∀ {F : Space d → ℝ},
      ContDiff ℝ 1 F → HasCompactSupport F →
      IZ (fun x ↦ (x.ofLp c) ^ l * partialDeriv d u F x) := by
    intro c u huc F hF_cd hF_supp
    let p : MvPolynomial (Fin d) ℝ := (MvPolynomial.X (R := ℝ) c) ^ l
    have hp_cd : ContDiff ℝ 1 (polyToField p) := (contDiff_polyToField p).of_le le_top
    have hp_eval : ∀ x : Space d, polyToField p x = (x.ofLp c) ^ l := fun x ↦ by
      simp [p, polyToField_apply, MvPolynomial.eval_X]
    have hpu : partialDeriv d u (polyToField p) = 0 := by
      rw [partialDeriv_polyToField, hp0 c u huc.symm l, polyToField_zero]
    have hcd0 : Continuous (fun x : Space d ↦ (x.ofLp c) ^ l) :=
      (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.pow l
    have hu_eq : iteratedPartial d ![u] F = partialDeriv d u F :=
      funext fun x ↦ iteratedPartial_fin1 ![u] F x
    have hu_cont : Continuous (partialDeriv d u F) := by
      rw [← hu_eq]
      exact (contDiff_iteratedPartial (r := 0) ![u] (by simpa using hF_cd)).continuous
    have hu_supp : HasCompactSupport (partialDeriv d u F) := by
      rw [← hu_eq]; exact hasCompactSupport_iteratedPartial ![u] hF_supp
    refine ⟨(hcd0.mul hu_cont).integrable_of_hasCompactSupport hu_supp.mul_left, ?_⟩
    have h1 := integral_mul_partialDeriv_eq_neg u hp_cd hF_cd hF_supp
    simp_rw [hp_eval, hpu] at h1
    simpa using h1
  have hIZ_pow2 : ∀ (c u v : Fin d), (u ≠ c ∨ v ≠ c) → ∀ {F : Space d → ℝ},
      ContDiff ℝ 2 F → HasCompactSupport F →
      IZ (fun x ↦ (x.ofLp c) ^ l * partialDeriv d u (partialDeriv d v F) x) := by
    intro c u v huv F hF_cd hF_supp
    let p : MvPolynomial (Fin d) ℝ := (MvPolynomial.X (R := ℝ) c) ^ l
    have hp_cd : ContDiff ℝ 3 (polyToField p) := (contDiff_polyToField p).of_le le_top
    have hp_eval : ∀ x : Space d, polyToField p x = (x.ofLp c) ^ l := fun x ↦ by
      simp [p, polyToField_apply, MvPolynomial.eval_X]
    have huv_eq : iteratedPartial d ![u, v] F =
        fun x ↦ partialDeriv d u (partialDeriv d v F) x :=
      funext fun x ↦ iteratedPartial_fin2 ![u, v] F x
    have hcd0 : Continuous (fun x : Space d ↦ (x.ofLp c) ^ l) :=
      (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.pow l
    have huv_cont : Continuous (fun x ↦ partialDeriv d u (partialDeriv d v F) x) := by
      rw [← huv_eq]
      exact (contDiff_iteratedPartial (r := 0) ![u, v] (by simpa using hF_cd)).continuous
    have huv_supp : HasCompactSupport (fun x ↦ partialDeriv d u (partialDeriv d v F) x) := by
      rw [← huv_eq]; exact hasCompactSupport_iteratedPartial ![u, v] hF_supp
    refine ⟨(hcd0.mul huv_cont).integrable_of_hasCompactSupport huv_supp.mul_left, ?_⟩
    have h1 := integral_mul_iteratedPartial_eq ![u, v] hp_cd hF_cd hF_supp
    have hp_uv : iteratedPartial d ![u, v] (polyToField p) = 0 := by
      rw [iteratedPartial_polyToField]
      simp only [List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero, List.foldr_cons,
        List.foldr_nil, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases huv with huc | hvc
      · rw [MvPolynomial.pderiv_comm u v, hp0 c u huc.symm l, map_zero, polyToField_zero]
      · rw [hp0 c v hvc.symm l, map_zero, polyToField_zero]
    simp_rw [hp_eval, huv_eq, hp_uv] at h1
    simpa using h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `∂^i E = ρ^i`
    intro a b hab E hE_cd hE_supp
    simp_rw [lowRankOp_scalarGrad_apply]
    exact (hIZ_pow1 a b hab.symm hE_cd hE_supp).2
  · -- (2) `Δ E = ρ`
    intro H hH E hE_cd hE_supp
    simp_rw [lowRankOp_scalarLaplacian_apply]
    exact integral_harmonic_mul_laplacianField_eq_zero hH E hE_cd hE_supp
  · -- (3) `∂^{<i} ∂^{j>} E = ρ^{ij}`
    intro a b hab E hE_cd hE_supp
    refine hIZ_congr (hIZ_mul (1 / 2)
      (hIZ_add (hIZ_pow2 a a b (Or.inr hab.symm) hE_cd hE_supp)
        (hIZ_pow2 a b a (Or.inl hab.symm) hE_cd hE_supp))) fun x ↦ ?_
    simp only [lowRankOp_scalarTracelessHessian_apply, tracelessSym2_apply, symmetrize_rank2,
      Matrix.cons_val_zero, Matrix.cons_val_one, hab, ↓reduceIte, sub_zero]
    ring
  · -- (4) `∂^{[i} E^{j]} = ρ^{ij}`
    intro H hH E hE_cd hE_supp
    let idxLast : Fin d := ⟨d - 1, by omega⟩
    let f : Fin (d - 1) → Fin d := fun r ↦ r.castLE (by omega)
    let Hlift : MvPolynomial (Fin d) ℝ := MvPolynomial.rename f H
    obtain ⟨hHlift_harm, hHlift_last⟩ := harmonic_rename_castLE_props (by omega) hH
    have hint_term : ∀ i u v : Fin d,
        MeasureTheory.Integrable
          (fun x : Space d ↦
            partialDeriv d i (polyToField Hlift) x * partialDeriv d u (fun y ↦ E y v) x) := by
      intro i u v
      have h1_cont : Continuous (partialDeriv d i (polyToField Hlift)) := by
        rw [partialDeriv_polyToField]
        exact (differentiable_polyToField _).continuous
      have hu_eq : iteratedPartial d ![u] (fun y ↦ E y v) = partialDeriv d u (fun y ↦ E y v) :=
        funext fun x ↦ iteratedPartial_fin1 ![u] _ x
      have h2_cont : Continuous (partialDeriv d u (fun y ↦ E y v)) := by
        rw [← hu_eq]
        exact (contDiff_iteratedPartial (r := 0) ![u] (by simpa using hE_cd v)).continuous
      have h2_supp : HasCompactSupport (partialDeriv d u (fun y ↦ E y v)) := by
        rw [← hu_eq]; exact hasCompactSupport_iteratedPartial ![u] (hE_supp v)
      exact (h1_cont.mul h2_cont).integrable_of_hasCompactSupport h2_supp.mul_left
    have hrew_i : ∀ i : Fin d,
        (∫ x : Space d,
          partialDeriv d i (polyToField Hlift) x * lowRankOp_vectorCurl d E x ![i, idxLast]) =
        -∫ x : Space d,
          polyToField (MvPolynomial.pderiv i (MvPolynomial.pderiv i Hlift)) x * E x idxLast := by
      intro i
      have hpw : ∀ x : Space d,
          partialDeriv d i (polyToField Hlift) x * lowRankOp_vectorCurl d E x ![i, idxLast] =
            partialDeriv d i (polyToField Hlift) x * partialDeriv d i (fun y ↦ E y idxLast) x -
              partialDeriv d i (polyToField Hlift) x *
                partialDeriv d idxLast (fun y ↦ E y i) x := fun x ↦ by
        simp only [lowRankOp_vectorCurl_apply, antisymmetrize2_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_sub]
      simp_rw [hpw]
      rw [MeasureTheory.integral_sub (hint_term i i idxLast) (hint_term i idxLast i)]
      have hcd1 : ContDiff ℝ 1 (partialDeriv d i (polyToField Hlift)) := by
        rw [partialDeriv_polyToField]; exact (contDiff_polyToField _).of_le le_top
      rw [integral_mul_partialDeriv_eq_neg i hcd1 (hE_cd idxLast) (hE_supp idxLast),
        integral_mul_partialDeriv_eq_neg idxLast hcd1 (hE_cd i) (hE_supp i)]
      have h1_eq : partialDeriv d i (partialDeriv d i (polyToField Hlift)) =
          polyToField (MvPolynomial.pderiv i (MvPolynomial.pderiv i Hlift)) := by
        rw [partialDeriv_polyToField, partialDeriv_polyToField]
      have h2_zero : partialDeriv d idxLast (partialDeriv d i (polyToField Hlift)) = 0 := by
        rw [partialDeriv_polyToField, partialDeriv_polyToField,
          MvPolynomial.pderiv_comm idxLast i, hHlift_last, map_zero, polyToField_zero]
      simp_rw [h1_eq, h2_zero]
      simp
    have hint_outer : ∀ i : Fin d,
        MeasureTheory.Integrable
          (fun x : Space d ↦
            partialDeriv d i (polyToField Hlift) x * lowRankOp_vectorCurl d E x ![i, idxLast]) :=
      fun i ↦ ((hint_term i i idxLast).sub (hint_term i idxLast i)).congr
        (Filter.Eventually.of_forall fun x ↦ by
          simp [lowRankOp_vectorCurl_apply, antisymmetrize2_apply, mul_sub])
    change (∫ x : Space d, ∑ i : Fin d,
      partialDeriv d i (polyToField Hlift) x * lowRankOp_vectorCurl d E x ![i, idxLast]) = 0
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_outer i]
    simp_rw [hrew_i, Finset.sum_neg_distrib, neg_eq_zero]
    have hint_lap : ∀ i : Fin d,
        MeasureTheory.Integrable
          (fun x : Space d ↦
            polyToField (MvPolynomial.pderiv i (MvPolynomial.pderiv i Hlift)) x * E x idxLast) :=
      fun i ↦ ((differentiable_polyToField _).continuous.mul
        (hE_cd idxLast).continuous).integrable_of_hasCompactSupport (hE_supp idxLast).mul_left
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_lap i]
    have hlap0 : ∀ x : Space d,
        (∑ i : Fin d,
          polyToField (MvPolynomial.pderiv i (MvPolynomial.pderiv i Hlift)) x * E x idxLast) =
          0 := by
      intro x
      have hp2 : ∀ i : Fin d,
          polyToField (MvPolynomial.pderiv i (MvPolynomial.pderiv i Hlift)) x =
            partialDeriv d i (partialDeriv d i (polyToField Hlift)) x := fun i ↦ by
        rw [partialDeriv_polyToField, partialDeriv_polyToField]
      simp_rw [hp2, ← Finset.sum_mul, ← laplacianField_apply]
      have hlap_eq := congrFun (laplacianField_polyToField Hlift) x
      rw [hlap_eq, (MvPolynomial.mem_harmonicSubmodule_iff.1 hHlift_harm).2, polyToField_zero]
      simp
    simp_rw [hlap0, MeasureTheory.integral_zero]
  · -- (5) `∂^{<i} E^{j>} = ρ^{ij}`
    intro a b c hab hac hbc E hE_cd hE_supp
    refine hIZ_congr (hIZ_mul (1 / 2)
      (hIZ_add (hIZ_pow1 c a hac (hE_cd b) (hE_supp b))
        (hIZ_pow1 c b hbc (hE_cd a) (hE_supp a)))) fun x ↦ ?_
    simp only [lowRankOp_vectorTracelessSym_apply, tracelessSym2_apply, symmetrize_rank2,
      Matrix.cons_val_zero, Matrix.cons_val_one, hab, ↓reduceIte, sub_zero]
    ring
  · -- (6) `Δ E^i = ρ^i`
    intro a H hH E hE_cd hE_supp
    simp_rw [lowRankOp_vectorLaplacian_apply]
    exact integral_harmonic_mul_laplacianField_eq_zero hH (fun x ↦ E x a) hE_cd hE_supp
  · -- (7) `∂^{<i} ∂^{j>} E_j = ρ^i`
    intro H hH E hE_cd hE_supp
    let idxLast : Fin d := ⟨d - 1, by omega⟩
    let f : Fin (d - 1) → Fin d := fun r ↦ r.castLE (by omega)
    let Hlift : MvPolynomial (Fin d) ℝ := MvPolynomial.rename f H
    obtain ⟨hHlift_harm, hHlift_last⟩ := harmonic_rename_castLE_props (by omega) hH
    have hHlift_eval : ∀ x : Space d,
        polyToField Hlift x =
          MvPolynomial.eval (fun r : Fin (d - 1) ↦ x.ofLp (r.castLE (by omega))) H := fun x ↦ by
      simp [Hlift, polyToField_apply, MvPolynomial.eval_rename, f]; rfl
    simp_rw [← hHlift_eval]
    have hint_ab : ∀ j a b : Fin d,
        MeasureTheory.Integrable
          (fun x : Space d ↦
            polyToField Hlift x *
              partialDeriv d a (partialDeriv d b (fun y ↦ E y j)) x) := by
      intro j a b
      have hab_eq : iteratedPartial d ![a, b] (fun y ↦ E y j) =
          fun x ↦ partialDeriv d a (partialDeriv d b (fun y ↦ E y j)) x :=
        funext fun x ↦ iteratedPartial_fin2 ![a, b] _ x
      have h2_cont : Continuous (fun x ↦
          partialDeriv d a (partialDeriv d b (fun y ↦ E y j)) x) := by
        rw [← hab_eq]
        exact (contDiff_iteratedPartial (r := 0) ![a, b] (by simpa using hE_cd j)).continuous
      have h2_supp : HasCompactSupport (fun x ↦
          partialDeriv d a (partialDeriv d b (fun y ↦ E y j)) x) := by
        rw [← hab_eq]; exact hasCompactSupport_iteratedPartial ![a, b] (hE_supp j)
      exact ((differentiable_polyToField Hlift).continuous.mul
        h2_cont).integrable_of_hasCompactSupport h2_supp.mul_left
    have hibp_ab : ∀ j a b : Fin d,
        (∫ x : Space d,
          polyToField Hlift x * partialDeriv d a (partialDeriv d b (fun y ↦ E y j)) x) =
        ∫ x : Space d,
          polyToField (MvPolynomial.pderiv a (MvPolynomial.pderiv b Hlift)) x * E x j := by
      intro j a b
      have h1 := integral_mul_iteratedPartial_eq ![a, b]
        ((contDiff_polyToField Hlift).of_le le_top) (hE_cd j) (hE_supp j)
      have hab_eq : ∀ x, iteratedPartial d ![a, b] (fun y ↦ E y j) x =
          partialDeriv d a (partialDeriv d b (fun y ↦ E y j)) x :=
        fun x ↦ iteratedPartial_fin2 ![a, b] _ x
      have hp_eq : iteratedPartial d ![a, b] (polyToField Hlift) =
          polyToField (MvPolynomial.pderiv a (MvPolynomial.pderiv b Hlift)) := by
        rw [iteratedPartial_polyToField]
        simp [List.ofFn_succ]
      simp_rw [hab_eq, hp_eq] at h1
      simpa using h1
    have hIZ_last : ∀ j u v : Fin d, (u = idxLast ∨ v = idxLast) →
        IZ (fun x ↦
          polyToField Hlift x * partialDeriv d u (partialDeriv d v (fun y ↦ E y j)) x) := by
      intro j u v huv
      refine ⟨hint_ab j u v, ?_⟩
      rw [hibp_ab j u v]
      have hpz : MvPolynomial.pderiv u (MvPolynomial.pderiv v Hlift) = 0 := by
        rcases huv with rfl | rfl
        · rw [MvPolynomial.pderiv_comm idxLast v, hHlift_last, map_zero]
        · rw [hHlift_last, map_zero]
      simp [hpz]
    have hIZ_trace : ∀ j : Fin d,
        IZ (fun x ↦ ∑ a : Fin d,
          polyToField Hlift x * partialDeriv d a (partialDeriv d a (fun y ↦ E y j)) x) := by
      intro j
      refine ⟨MeasureTheory.integrable_finsetSum Finset.univ fun a _ ↦ hint_ab j a a, ?_⟩
      rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦ hint_ab j a a]
      simp_rw [hibp_ab j _ _]
      have hint_aa : ∀ a : Fin d,
          MeasureTheory.Integrable
            (fun x : Space d ↦
              polyToField (MvPolynomial.pderiv a (MvPolynomial.pderiv a Hlift)) x * E x j) :=
        fun a ↦ ((differentiable_polyToField _).continuous.mul
          (hE_cd j).continuous).integrable_of_hasCompactSupport (hE_supp j).mul_left
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦ hint_aa a]
      have h0 : ∀ x : Space d,
          (∑ a : Fin d,
            polyToField (MvPolynomial.pderiv a (MvPolynomial.pderiv a Hlift)) x * E x j) = 0 := by
        intro x
        rw [← Finset.sum_mul]
        have hsum_eq : (∑ a : Fin d,
            polyToField (MvPolynomial.pderiv a (MvPolynomial.pderiv a Hlift)) x) =
              polyToField (MvPolynomial.laplacian Hlift) x := by
          simp_rw [polyToField_apply]
          rw [← map_sum, ← MvPolynomial.laplacian_apply]
        rw [hsum_eq, (MvPolynomial.mem_harmonicSubmodule_iff.1 hHlift_harm).2, polyToField_zero]
        simp
      simp_rw [h0, MeasureTheory.integral_zero]
    have hIZ_j : ∀ j : Fin d,
        IZ (fun x ↦
          polyToField Hlift x *
            (tracelessSym2 d
              (fun idx ↦ partialDeriv d (idx 0) (partialDeriv d (idx 1) (fun y ↦ E y j)) x))
              ![idxLast, j]) := by
      intro j
      have h1 := hIZ_mul (1 / 2)
        (hIZ_add (hIZ_last j idxLast j (Or.inl rfl)) (hIZ_last j j idxLast (Or.inr rfl)))
      have h2 : IZ (fun x ↦
          if idxLast = j then ((d : ℝ))⁻¹ * ∑ a : Fin d,
            polyToField Hlift x * partialDeriv d a (partialDeriv d a (fun y ↦ E y j)) x
          else 0) := by
        by_cases hlj : idxLast = j
        · simp only [hlj, ↓reduceIte]; exact hIZ_mul ((d : ℝ))⁻¹ (hIZ_trace j)
        · simp only [hlj, ↓reduceIte]
          exact ⟨MeasureTheory.integrable_zero _ _ _, MeasureTheory.integral_zero _ _⟩
      have hsub := hIZ_sub h1 h2
      have hpw : ∀ x : Space d,
          polyToField Hlift x *
            (tracelessSym2 d
              (fun idx ↦ partialDeriv d (idx 0) (partialDeriv d (idx 1) (fun y ↦ E y j)) x))
              ![idxLast, j] =
          (1 / 2 : ℝ) *
            (polyToField Hlift x * partialDeriv d idxLast (partialDeriv d j (fun y ↦ E y j)) x +
              polyToField Hlift x * partialDeriv d j (partialDeriv d idxLast (fun y ↦ E y j)) x) -
          (if idxLast = j then ((d : ℝ))⁻¹ * ∑ a : Fin d,
            polyToField Hlift x * partialDeriv d a (partialDeriv d a (fun y ↦ E y j)) x
          else 0) := by
        intro x
        simp only [tracelessSym2_apply, symmetrize_rank2, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        split_ifs
        · simp only [mul_sub, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · ring
      exact ⟨hsub.1.congr (Filter.Eventually.of_forall fun x ↦ (hpw x).symm),
        hIZ_congr hsub hpw⟩
    change (∫ x : Space d, polyToField Hlift x * lowRankOp_vectorTracelessDiv d E x idxLast) = 0
    simp only [lowRankOp_vectorTracelessDiv_apply, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hIZ_j j).1]
    exact Finset.sum_eq_zero fun j _ ↦ (hIZ_j j).2
  · -- (8) `∂^{<i} ∂^j E^{k>} = ρ^{ijk}`
    intro a b c hab hac hbc E hE_cd hE_supp
    have h12 := hIZ_add (hIZ_pow2 c a b (Or.inl hac) (hE_cd c) (hE_supp c))
      (hIZ_pow2 c a c (Or.inl hac) (hE_cd b) (hE_supp b))
    have h34 := hIZ_add (hIZ_pow2 c b c (Or.inl hbc) (hE_cd a) (hE_supp a))
      (hIZ_pow2 c b a (Or.inl hbc) (hE_cd c) (hE_supp c))
    have h56 := hIZ_add (hIZ_pow2 c c a (Or.inr hac) (hE_cd b) (hE_supp b))
      (hIZ_pow2 c c b (Or.inr hbc) (hE_cd a) (hE_supp a))
    refine hIZ_congr (hIZ_mul (1 / 6) (hIZ_add (hIZ_add h12 h34) h56)) fun x ↦ ?_
    simp only [lowRankOp_vectorTracelessSym2_apply, tracelessSym3_apply, symmetrize_rank3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hab, hbc, hac.symm, ↓reduceIte, add_zero, mul_zero, sub_zero]
    ring
  · -- (9) Hook operator `(Y_{∧2 ∨ □}) ∂^{<i'} ∂^{j'>} E^{k'} = ρ^{ijk}`
    intro a b c hab hac hbc E hE_cd hE_supp
    have h12 := hIZ_add (hIZ_pow2 c a b (Or.inl hac) (hE_cd c) (hE_supp c))
      (hIZ_pow2 c b a (Or.inl hbc) (hE_cd c) (hE_supp c))
    have h34 := hIZ_mul (1 / 2)
      (hIZ_add (hIZ_pow2 c b c (Or.inl hbc) (hE_cd a) (hE_supp a))
        (hIZ_pow2 c c b (Or.inr hbc) (hE_cd a) (hE_supp a)))
    have h56 := hIZ_mul (1 / 2)
      (hIZ_add (hIZ_pow2 c c a (Or.inr hac) (hE_cd b) (hE_supp b))
        (hIZ_pow2 c a c (Or.inl hac) (hE_cd b) (hE_supp b)))
    refine hIZ_congr (hIZ_mul (1 / 3) (hIZ_sub (hIZ_sub h12 h34) h56)) fun x ↦ ?_
    simp only [lowRankOp_vectorHook_apply, tracelessSym2_apply, symmetrize_rank2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ite_eq_right_iff.2 (fun h ↦ absurd h hab),
      ite_eq_right_iff.2 (fun h ↦ absurd h hbc),
      ite_eq_right_iff.2 (fun h ↦ absurd h hac.symm), sub_zero, mul_zero, add_zero]
    ring

end Papers.arxiv_2410_11678
