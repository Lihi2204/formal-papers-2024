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

public import Papers.arxiv_2410_11678.PFormElectrodynamics

/-!
# Cartan Hook Moments and Hyper-Fractonicity of $p$-Form Electrodynamics

This module formalizes the Cartan highest-weight hook multipole moments and intrinsic
hyper-fractonicity of $p$-form electrodynamics for all $2 \le p \le d$ from Section 4.2
(`eq. (39)`) of Erica Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"*
(`arXiv:2410.11678v1`), proved under standard Lean axioms:

* `Papers.arxiv_2410_11678.cartanHookSubmodule`: the Cartan highest-weight hook representation
  $\square^{\wedge(p-1)} \vee \square^{\vee l}$ (Young shape $(l + 1, 1^{p-2})$), cut out by
  column antisymmetry, row traceless symmetry, mixed column-row tracelessness, and vanishing of
  $p$-fold Garnir antisymmetrization (`mem_cartanHookSubmodule_iff`).
* `Papers.arxiv_2410_11678.pForm_conserved_cartanHook_moments`: conservation of all Cartan hook
  multipole moments on compactly supported $C^1$ antisymmetric $p$-form electric fields.
* `Papers.arxiv_2410_11678.exists_ne_zero_mem_cartanHookSubmodule`: explicit nontriviality of
  `cartanHookSubmodule d q l` whenever $q \ge 1$, $q + 1 \le d$, and $l \ge 1$.
* `Papers.arxiv_2410_11678.pFormKernel`, `Papers.arxiv_2410_11678.gaussLawOp_pFormKernel_eq`,
  and `Papers.arxiv_2410_11678.isHyperFractonic_pFormKernel`: the intrinsic rank-1 `GaussKernel`
  mapping $\dim(\square^{\wedge p})$ basis coordinates of $E(x)$ to
  $\dim(\square^{\wedge(p-1)})$ basis coordinates of $\rho(x)$, its exact bridge to
  `pFormGaussLawOp`, and hyper-fractonicity `IsHyperFractonic (pFormKernel d p)` for all
  $2 \le p \le d$.

## Source correspondence

* Section 4.2 (`forme-frattoniche2.tex`, lines 359–365): `eq. (39)` and Cartan hook projection.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

private lemma antisymmetrize_comp_perm {d k : ℕ} (F : Tensor d k) (ρ : Equiv.Perm (Fin k)) :
    antisymmetrize (fun v : Fin k → Fin d ↦ F (v ∘ ρ)) =
      ((Equiv.Perm.sign ρ : ℤ) : ℝ) • antisymmetrize F := by
  ext v
  simp only [antisymmetrize_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm ((Equiv.Perm.sign ρ : ℤ) : ℝ)]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun σ ↦ ?_
  have hcomp : (v ∘ σ) ∘ ρ = v ∘ (Equiv.mulRight ρ σ) := rfl
  have hsgn :
      ((Equiv.Perm.sign (Equiv.mulRight ρ σ) : ℤ) : ℝ) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) := by
    change ((Equiv.Perm.sign (σ * ρ) : ℤ) : ℝ) = _
    rw [map_mul, Units.val_mul, Int.cast_mul]
  have hsq : ((Equiv.Perm.sign ρ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) = 1 := by
    have h1 : (Equiv.Perm.sign ρ : ℤ) * (Equiv.Perm.sign ρ : ℤ) = 1 := by
      rw [← sq]; exact congrArg Units.val (Int.units_sq (Equiv.Perm.sign ρ))
    exact_mod_cast h1
  rw [hcomp, hsgn]
  calc
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ (Equiv.mulRight ρ σ))
      = (((Equiv.Perm.sign ρ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ)) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ (Equiv.mulRight ρ σ))) := by
          rw [hsq, one_mul]
    _ = ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
            F (v ∘ (Equiv.mulRight ρ σ))) := by ring

/-- The Cartan highest-weight hook submodule $\square^{\wedge q} \vee \square^{\vee l}$ inside
$\square^{\wedge q} \otimes \square^{\vee l}$ (Young shape $(l + 1, 1^{q-1})$ when $q, l \ge 1$),
cut out by column antisymmetry, row traceless symmetry, mixed column-row tracelessness, and
vanishing of $(q + 1)$-fold Garnir antisymmetrization. -/
def cartanHookSubmodule (d q l : ℕ) :
    Submodule ℝ ((Fin q → Fin d) → (Fin l → Fin d) → ℝ) where
  carrier :=
    {K | (∀ j, (fun i ↦ K i j) ∈ altTensor d q) ∧
      (∀ i, (fun j ↦ K i j) ∈ tracelessSymTensor d l) ∧
      (∀ (hq : 1 ≤ q) (hl : 1 ≤ l) (i_tail : Fin (q - 1) → Fin d) (j_tail : Fin (l - 1) → Fin d),
        (∑ a : Fin d,
          K ((Fin.cons a i_tail) ∘ Fin.cast (by omega : q = (q - 1) + 1))
            ((Fin.cons a j_tail) ∘ Fin.cast (by omega : l = (l - 1) + 1))) = 0) ∧
      (∀ (hl : 1 ≤ l) (j_tail : Fin (l - 1) → Fin d),
        antisymmetrize (d := d) (k := q + 1)
          (fun v : Fin (q + 1) → Fin d ↦
            K (fun s : Fin q ↦ v s.succ)
              ((Fin.cons (v 0) j_tail) ∘ Fin.cast (by omega : l = (l - 1) + 1))) = 0)}
  zero_mem' :=
    ⟨fun _ ↦ (altTensor d q).zero_mem,
     fun _ ↦ (tracelessSymTensor d l).zero_mem,
     fun _ _ _ _ ↦ by simp,
     fun _ _ ↦ map_zero _⟩
  add_mem' {K₁ K₂} h₁ h₂ :=
    ⟨fun j ↦ (altTensor d q).add_mem (h₁.1 j) (h₂.1 j),
     fun i ↦ (tracelessSymTensor d l).add_mem (h₁.2.1 i) (h₂.2.1 i),
     fun hq hl it jt ↦ by
       simp only [Pi.add_apply, Finset.sum_add_distrib, h₁.2.2.1 hq hl it jt,
         h₂.2.2.1 hq hl it jt, add_zero],
     fun hl jt ↦ by
       have hsplit :
           (fun v : Fin (q + 1) → Fin d ↦
               (K₁ + K₂) (fun s ↦ v s.succ)
                 ((Fin.cons (v 0) jt) ∘ Fin.cast (by omega : l = (l - 1) + 1))) =
             (fun v ↦ K₁ (fun s ↦ v s.succ) ((Fin.cons (v 0) jt) ∘ Fin.cast (by omega))) +
               (fun v ↦ K₂ (fun s ↦ v s.succ) ((Fin.cons (v 0) jt) ∘ Fin.cast (by omega))) :=
         rfl
       rw [hsplit, map_add, h₁.2.2.2 hl jt, h₂.2.2.2 hl jt, add_zero]⟩
  smul_mem' c {K} h :=
    ⟨fun j ↦ (altTensor d q).smul_mem c (h.1 j),
     fun i ↦ (tracelessSymTensor d l).smul_mem c (h.2.1 i),
     fun hq hl it jt ↦ by
       simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.2.2.1 hq hl it jt, mul_zero],
     fun hl jt ↦ by
       have hsplit :
           (fun v : Fin (q + 1) → Fin d ↦
               (c • K) (fun s ↦ v s.succ)
                 ((Fin.cons (v 0) jt) ∘ Fin.cast (by omega : l = (l - 1) + 1))) =
             c • (fun v ↦ K (fun s ↦ v s.succ) ((Fin.cons (v 0) jt) ∘ Fin.cast (by omega))) :=
         rfl
       rw [hsplit, map_smul, h.2.2.2 hl jt, smul_zero]⟩

@[simp]
theorem mem_cartanHookSubmodule_iff {d q l : ℕ}
    {K : (Fin q → Fin d) → (Fin l → Fin d) → ℝ} :
    K ∈ cartanHookSubmodule d q l ↔
      (∀ j, (fun i ↦ K i j) ∈ altTensor d q) ∧
        (∀ i, (fun j ↦ K i j) ∈ tracelessSymTensor d l) ∧
        (∀ (hq : 1 ≤ q) (hl : 1 ≤ l)
            (i_tail : Fin (q - 1) → Fin d) (j_tail : Fin (l - 1) → Fin d),
          (∑ a : Fin d,
            K ((Fin.cons a i_tail) ∘ Fin.cast (by omega : q = (q - 1) + 1))
              ((Fin.cons a j_tail) ∘ Fin.cast (by omega : l = (l - 1) + 1))) = 0) ∧
        (∀ (hl : 1 ≤ l) (j_tail : Fin (l - 1) → Fin d),
          antisymmetrize (d := d) (k := q + 1)
            (fun v : Fin (q + 1) → Fin d ↦
              K (fun s : Fin q ↦ v s.succ)
                ((Fin.cons (v 0) j_tail) ∘ Fin.cast (by omega : l = (l - 1) + 1))) = 0) := by
  unfold cartanHookSubmodule; rfl

private lemma continuous_partialDeriv {d : ℕ} {f : Space d → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) : Continuous (partialDeriv d i f) := by
  have heq : iteratedPartial d ![i] f = partialDeriv d i f := by
    simp [iteratedPartial_succ, iteratedPartial_zero]
  rw [← heq]
  exact (contDiff_iteratedPartial (r := 0) ![i] (by simpa using hf)).continuous

private lemma hasCompactSupport_partialDeriv {d : ℕ} {f : Space d → ℝ}
    (hf : HasCompactSupport f) (i : Fin d) : HasCompactSupport (partialDeriv d i f) := by
  have heq : iteratedPartial d ![i] f = partialDeriv d i f := by
    simp [iteratedPartial_succ, iteratedPartial_zero]
  rw [← heq]
  exact hasCompactSupport_iteratedPartial ![i] hf

private lemma integral_sum_mul_partialDeriv_eq_neg {d : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → Fin d) {F G : ι → Space d → ℝ}
    (hF : ∀ k, ContDiff ℝ 1 (F k)) (hG : ∀ k, ContDiff ℝ 1 (G k))
    (hG_supp : ∀ k, HasCompactSupport (G k)) :
    (∫ x : Space d, ∑ k : ι, F k x * partialDeriv d (a k) (G k) x) =
      -∫ x : Space d, ∑ k : ι, partialDeriv d (a k) (F k) x * G k x := by
  have hint1 : ∀ k : ι, MeasureTheory.Integrable (fun x ↦ F k x * partialDeriv d (a k) (G k) x) :=
    fun k ↦ ((hF k).continuous.mul
      (continuous_partialDeriv (hG k) (a k))).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hG_supp k) (a k)).mul_left
  have hint2 : ∀ k : ι, MeasureTheory.Integrable (fun x ↦ partialDeriv d (a k) (F k) x * G k x) :=
    fun k ↦ ((continuous_partialDeriv (hF k) (a k)).mul
      (hG k).continuous).integrable_of_hasCompactSupport
      (hG_supp k).mul_left
  rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint1 k]
  simp_rw [fun k ↦ integral_mul_partialDeriv_eq_neg (a k) (hF k) (hG k) (hG_supp k)]
  rw [Finset.sum_neg_distrib, ← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint2 k]

private lemma sum_antisymmetrize_mul_eq_of_mem_altTensor {d k : ℕ}
    (F G : Tensor d k) (hG : G ∈ altTensor d k) :
    (∑ v : Fin k → Fin d, antisymmetrize F v * G v) = ∑ v : Fin k → Fin d, F v * G v := by
  simp only [antisymmetrize_apply]
  have hpull :
      (∑ v : Fin k → Fin d,
          (((Nat.factorial k : ℝ))⁻¹ *
              ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ)) * G v) =
        ((Nat.factorial k : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin k),
            ∑ v : Fin k → Fin d, ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ) * G v := by
    have h1 : ∀ v : Fin k → Fin d,
        (((Nat.factorial k : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ)) * G v =
          ((Nat.factorial k : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ) * G v := by
      intro v; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    simp_rw [h1, ← Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hpull]
  have hσ_inv : ∀ σ : Equiv.Perm (Fin k),
      (∑ v : Fin k → Fin d, ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ) * G v) =
        ∑ v : Fin k → Fin d, F v * G v := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _ fun v ↦ ?_
    have harg : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) v = v ∘ σ := by ext r; simp
    rw [harg]
    change ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ) * G v = F (v ∘ σ) * G (v ∘ σ)
    rw [hG σ v]; ring
  simp_rw [hσ_inv, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- **Conservation of all Cartan hook multipole moments in $p$-form electrodynamics**:
for every hook tensor $K \in \square^{\wedge(p-1)} \vee \square^{\vee l}$
(`cartanHookSubmodule d (q + 1) l`, where $p = q + 2$) and every compactly supported $C^1$
antisymmetric $p$-form electric field $E$,
$$\int_{\mathbb{R}^d} \sum_{i_1,\dots,i_{p-1}} \sum_{j_1,\dots,j_l}
  K_{i_1\dots i_{p-1},\,j_1\dots j_l}\, x^{j_1}\dots x^{j_l}\,
  \rho^{i_1\dots i_{p-1}}(x)\,dx = 0.$$ -/
theorem pForm_conserved_cartanHook_moments {d q l : ℕ}
    {K : (Fin (q + 1) → Fin d) → (Fin l → Fin d) → ℝ}
    (hK : K ∈ cartanHookSubmodule d (q + 1) l)
    (E : Space d → Tensor d (q + 2))
    (hE_alt : ∀ x : Space d, E x ∈ altTensor d (q + 2))
    (hE_smooth : ∀ idx : Fin (q + 2) → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin (q + 2) → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    (∫ x : Space d,
      ∑ i : Fin (q + 1) → Fin d, ∑ j : Fin l → Fin d,
        K i j * coordMonomial j x * pFormGaussLawOp d (q + 2) E x i) = 0 := by
  rcases (mem_cartanHookSubmodule_iff.1 hK) with ⟨_, hK_row, _, hK_garnir⟩
  let P : (Fin (q + 1) → Fin d) → Space d → ℝ :=
    fun i ↦ polyToField (tensorToPoly (fun j ↦ K i j))
  have hP_eq : ∀ i x, P i x = ∑ j : Fin l → Fin d, K i j * coordMonomial j x := by
    intro i x; simp [P, tensorToPoly_apply, coordMonomial_apply]
  have hP_cd : ∀ i, ContDiff ℝ ⊤ (P i) := fun _ ↦ contDiff_polyToField _
  have hintegrand : ∀ x : Space d,
      (∑ i : Fin (q + 1) → Fin d, ∑ j : Fin l → Fin d,
          K i j * coordMonomial j x * pFormGaussLawOp d (q + 2) E x i) =
        ∑ k : (Fin (q + 1) → Fin d) × Fin d,
          P k.1 x * partialDeriv d k.2 (fun y ↦ E y (Fin.cons k.2 k.1)) x := by
    intro x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, ← hP_eq i x, pFormGaussLawOp_apply]
    split_ifs with hp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hidx : ((Fin.cons a i) ∘ Fin.cast (by omega : q + 2 = (q + 2 - 1) + 1)) =
          Fin.cons a i := by ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
      rw [hidx]
    · omega
  simp_rw [hintegrand]
  rw [integral_sum_mul_partialDeriv_eq_neg
    (a := fun k : (Fin (q + 1) → Fin d) × Fin d ↦ k.2)
    (F := fun k ↦ P k.1) (G := fun k y ↦ E y (Fin.cons k.2 k.1))
    (fun k ↦ (hP_cd k.1).of_le le_top) (fun _ ↦ hE_smooth _) (fun _ ↦ hE_supp _)]
  have hpointwise : ∀ x : Space d,
      (∑ k : (Fin (q + 1) → Fin d) × Fin d,
        partialDeriv d k.2 (P k.1) x * E x (Fin.cons k.2 k.1)) = 0 := by
    intro x
    rw [Fintype.sum_prod_type]
    cases l with
    | zero =>
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      have hC : tensorToPoly (fun j : Fin 0 → Fin d ↦ K i j) =
          MvPolynomial.C (σ := Fin d) (K i Fin.elim0) := by
        have hdef : (default : Fin 0 → Fin d) = Fin.elim0 := Subsingleton.elim _ _
        simp [tensorToPoly_apply, hdef, MvPolynomial.smul_eq_C_mul]
      dsimp only [P]
      rw [partialDeriv_polyToField, hC, MvPolynomial.pderiv_C, polyToField_zero,
        Pi.zero_apply, zero_mul]
    | succ m =>
      have hpderiv_P : ∀ (i : Fin (q + 1) → Fin d) (a : Fin d),
          partialDeriv d a (P i) x =
            ((m + 1 : ℕ) : ℝ) *
              ∑ j_tail : Fin m → Fin d, K i (Fin.cons a j_tail) * coordMonomial j_tail x := by
        intro i a; dsimp only [P]
        rw [partialDeriv_polyToField,
          pderiv_tensorToPoly (tracelessSymTensor_le_symTensor d (m + 1) (hK_row i)) a]
        simp [tensorToPoly_apply, polyToField_apply, coordMonomial_apply, Finset.mul_sum]
      simp_rw [hpderiv_P]
      have hreord :
          (∑ i : Fin (q + 1) → Fin d, ∑ a : Fin d,
              (((m + 1 : ℕ) : ℝ) *
                ∑ jt : Fin m → Fin d, K i (Fin.cons a jt) * coordMonomial jt x) *
                E x (Fin.cons a i)) =
            ((m + 1 : ℕ) : ℝ) *
              ∑ jt : Fin m → Fin d, coordMonomial jt x *
                (∑ a : Fin d, ∑ i : Fin (q + 1) → Fin d,
                  K i (Fin.cons a jt) * E x (Fin.cons a i)) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        calc
          (∑ a : Fin d, ∑ i : Fin (q + 1) → Fin d, ∑ jt : Fin m → Fin d,
              ((m + 1 : ℕ) : ℝ) * (K i (Fin.cons a jt) * coordMonomial jt x) *
                E x (Fin.cons a i))
            = ∑ a : Fin d, ∑ jt : Fin m → Fin d, ∑ i : Fin (q + 1) → Fin d,
                ((m + 1 : ℕ) : ℝ) * (coordMonomial jt x *
                  (K i (Fin.cons a jt) * E x (Fin.cons a i))) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun jt _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          _ = _ := by rw [Finset.sum_comm]
      rw [hreord]
      suffices hinner_zero : ∀ jt : Fin m → Fin d,
          (∑ a : Fin d, ∑ i : Fin (q + 1) → Fin d,
            K i (Fin.cons a jt) * E x (Fin.cons a i)) = 0 by
        simp [hinner_zero]
      intro jt
      let split1 : (Fin (q + 2) → Fin d) ≃ Fin d × (Fin (q + 1) → Fin d) :=
        { toFun := fun v ↦ (v 0, fun s ↦ v s.succ)
          invFun := fun ⟨a, i⟩ ↦ Fin.cons a i
          left_inv := fun v ↦ Fin.cons_self_tail v
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let F : Tensor d (q + 2) := fun v ↦ K (fun s ↦ v s.succ) (Fin.cons (v 0) jt)
      have hsplit_eq :
          (∑ a : Fin d, ∑ i : Fin (q + 1) → Fin d,
              K i (Fin.cons a jt) * E x (Fin.cons a i)) =
            ∑ v : Fin (q + 2) → Fin d, F v * E x v := by
        rw [← split1.symm.sum_comp, Fintype.sum_prod_type]; rfl
      rw [hsplit_eq, ← sum_antisymmetrize_mul_eq_of_mem_altTensor F (E x) (hE_alt x)]
      have hgarn := hK_garnir (Nat.succ_pos m) jt
      have hcast_eq : F = fun v : Fin (q + 2) → Fin d ↦
          K (fun s ↦ v s.succ)
            ((Fin.cons (v 0) jt) ∘ Fin.cast (by omega : m + 1 = (m + 1 - 1) + 1)) := by
        ext v; rfl
      rw [hcast_eq, hgarn]; simp
  simp_rw [hpointwise]; simp

private lemma slice_mem_tracelessSymTensor {d r : ℕ} {T : Tensor d (r + 1)}
    (hT : T ∈ tracelessSymTensor d (r + 1)) (a : Fin d) :
    (fun idx' : Fin r → Fin d ↦ T (Fin.cons a idx')) ∈ tracelessSymTensor d r := by
  have hsymT : T ∈ symTensor d (r + 1) := tracelessSymTensor_le_symTensor d (r + 1) hT
  have hsym_slice : (fun idx' : Fin r → Fin d ↦ T (Fin.cons a idx')) ∈ symTensor d r := by
    intro σ idx'
    let σ' : Equiv.Perm (Fin (r + 1)) :=
      { toFun := Fin.cases 0 (fun s ↦ (σ s).succ)
        invFun := Fin.cases 0 (fun s ↦ (σ.symm s).succ)
        left_inv := fun z ↦ Fin.cases rfl (fun s ↦ by simp) z
        right_inv := fun z ↦ Fin.cases rfl (fun s ↦ by simp) z }
    have hcomp : (Fin.cons a (idx' ∘ σ) : Fin (r + 1) → Fin d) = (Fin.cons a idx') ∘ σ' :=
      funext fun z ↦ Fin.cases rfl (fun _ ↦ rfl) z
    change T (Fin.cons a (idx' ∘ σ)) = T (Fin.cons a idx')
    rw [hcomp]; exact hsymT σ' (Fin.cons a idx')
  have hP_harm : tensorToPoly T ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ (r + 1) :=
    (tracelessSymHarmonicEquiv d (r + 1) ⟨T, hT⟩).2
  rcases MvPolynomial.mem_harmonicSubmodule_iff.1 hP_harm with ⟨hP_hom, hP_lap⟩
  have hpderiv_harm :
      MvPolynomial.pderiv a (tensorToPoly T) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ r := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    refine ⟨by simpa using hP_hom.pderiv (i := a), ?_⟩
    rw [MvPolynomial.laplacian_apply] at hP_lap ⊢
    have hcomm :
        (∑ j : Fin d,
            MvPolynomial.pderiv j (MvPolynomial.pderiv j
              (MvPolynomial.pderiv a (tensorToPoly T)))) =
          MvPolynomial.pderiv a
            (∑ j : Fin d, MvPolynomial.pderiv j (MvPolynomial.pderiv j (tensorToPoly T))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [MvPolynomial.pderiv_comm j a, MvPolynomial.pderiv_comm j a]
    rw [hcomm, hP_lap, map_zero]
  rw [pderiv_tensorToPoly hsymT a] at hpderiv_harm
  have hr_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hslice_harm :
      tensorToPoly (fun idx' : Fin r → Fin d ↦ T (Fin.cons a idx')) ∈
        MvPolynomial.harmonicSubmodule (Fin d) ℝ r := by
    have hsm := Submodule.smul_mem (MvPolynomial.harmonicSubmodule (Fin d) ℝ r)
      (((r + 1 : ℕ) : ℝ))⁻¹ hpderiv_harm
    rwa [inv_smul_smul₀ hr_ne] at hsm
  rw [← polyToSymTensor_tensorToPoly hsym_slice]
  exact ((tracelessSymHarmonicEquiv d r).symm
    ⟨tensorToPoly (fun idx' : Fin r → Fin d ↦ T (Fin.cons a idx')), hslice_harm⟩).2

/-- **Nontriviality of the Cartan hook submodule**: whenever $q \ge 1$, $q + 1 \le d$, and
$l \ge 1$, the hook representation `cartanHookSubmodule d q l` contains a nonzero tensor. -/
theorem exists_ne_zero_mem_cartanHookSubmodule {d q l : ℕ}
    (hq : 1 ≤ q) (hd : q + 1 ≤ d) (hl : 1 ≤ l) :
    ∃ K ∈ cartanHookSubmodule d q l, K ≠ 0 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  obtain ⟨T₂, hT₂, hT₂_ne⟩ := exists_ne_zero_mem_tracelessSymTensor (by decide : 2 ≤ 2) (m + 2)
  rw [mem_tracelessSymTensor_add_two_iff] at hT₂
  let T_lift : Tensor d (m + 2) := fun u ↦
    if hu : ∀ r : Fin (m + 2), (u r : ℕ) < 2 then
      T₂ (fun r ↦ ⟨(u r : ℕ), hu r⟩)
    else 0
  have hT_lift_mem : T_lift ∈ tracelessSymTensor d (m + 2) := by
    rw [mem_tracelessSymTensor_add_two_iff]
    refine ⟨?_, ?_⟩
    · intro σ u
      dsimp only [T_lift, Function.comp_apply]
      by_cases hu : ∀ r : Fin (m + 2), (u r : ℕ) < 2
      · have huσ : ∀ r : Fin (m + 2), (u (σ r) : ℕ) < 2 := fun r ↦ hu (σ r)
        rw [dite_eq_left huσ, dite_eq_left hu]
        exact hT₂.1 σ (fun r ↦ ⟨(u r : ℕ), hu r⟩)
      · have huσ : ¬ ∀ r : Fin (m + 2), (u (σ r) : ℕ) < 2 :=
          fun hall ↦ hu fun r ↦ by simpa using hall (σ.symm r)
        rw [dite_eq_right huσ, dite_eq_right hu]
    · ext jt
      simp only [traceContract_apply, Pi.zero_apply]
      by_cases hjt : ∀ s : Fin m, (jt s : ℕ) < 2
      · let a₀ : Fin d := ⟨0, by omega⟩
        let a₁ : Fin d := ⟨1, by omega⟩
        have ha01 : a₀ ≠ a₁ := Fin.ne_of_val_ne (by simp [a₀, a₁])
        have hsub : (∑ a : Fin d, T_lift (Fin.cons a (Fin.cons a jt))) =
            ∑ a ∈ ({a₀, a₁} : Finset (Fin d)), T_lift (Fin.cons a (Fin.cons a jt)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha_not ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not
          have ha_ge : ¬ ((a : ℕ) < 2) := fun hlt ↦ by
            rcases (show (a : ℕ) = 0 ∨ (a : ℕ) = 1 by omega) with h0 | h1
            · exact ha_not.1 (Fin.ext h0)
            · exact ha_not.2 (Fin.ext h1)
          have hnot : ¬ ∀ r : Fin (m + 2),
              ((Fin.cons a (Fin.cons a jt) : Fin (m + 2) → Fin d) r : ℕ) < 2 :=
            fun hall ↦ ha_ge (hall 0)
          exact dite_eq_right hnot
        rw [hsub, Finset.sum_pair ha01]
        let jt₂ : Fin m → Fin 2 := fun s ↦ ⟨(jt s : ℕ), hjt s⟩
        have hv0 : T_lift (Fin.cons a₀ (Fin.cons a₀ jt)) = T₂ (Fin.cons 0 (Fin.cons 0 jt₂)) := by
          have hall0 : ∀ r : Fin (m + 2),
              ((Fin.cons a₀ (Fin.cons a₀ jt) : Fin (m + 2) → Fin d) r : ℕ) < 2 :=
            fun r ↦ Fin.cases (by simp [a₀]) (fun y ↦ Fin.cases (by simp [a₀]) hjt y) r
          dsimp only [T_lift]; rw [dite_eq_left hall0]
          congr 1; ext r; exact Fin.cases rfl (fun y ↦ Fin.cases rfl (fun _ ↦ rfl) y) r
        have hv1 : T_lift (Fin.cons a₁ (Fin.cons a₁ jt)) = T₂ (Fin.cons 1 (Fin.cons 1 jt₂)) := by
          have hall1 : ∀ r : Fin (m + 2),
              ((Fin.cons a₁ (Fin.cons a₁ jt) : Fin (m + 2) → Fin d) r : ℕ) < 2 :=
            fun r ↦ Fin.cases (by simp [a₁]) (fun y ↦ Fin.cases (by simp [a₁]) hjt y) r
          dsimp only [T_lift]; rw [dite_eq_left hall1]
          congr 1; ext r; exact Fin.cases rfl (fun y ↦ Fin.cases rfl (fun _ ↦ rfl) y) r
        rw [hv0, hv1]
        have htr2 := congrFun hT₂.2 jt₂
        simp only [traceContract_apply, Fin.sum_univ_two, Pi.zero_apply] at htr2
        exact htr2
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hnot : ¬ ∀ r : Fin (m + 2),
            ((Fin.cons a (Fin.cons a jt) : Fin (m + 2) → Fin d) r : ℕ) < 2 :=
          fun hall ↦ hjt fun s ↦ hall s.succ.succ
        exact dite_eq_right hnot
  let w : Tensor d q' := fun tail ↦
    ∏ s : Fin q', if (tail s : ℕ) = (s : ℕ) + 2 then 1 else 0
  let K : (Fin (q' + 1) → Fin d) → (Fin (m + 1) → Fin d) → ℝ := fun i j ↦
    antisymmetrize (d := d) (k := q' + 1)
      (fun i' : Fin (q' + 1) → Fin d ↦
        w (fun s : Fin q' ↦ i' s.succ) * T_lift (Fin.cons (i' 0) j)) i
  refine ⟨K, ?_, ?_⟩
  · rw [mem_cartanHookSubmodule_iff]
    refine ⟨fun j ↦ antisymmetrize_mem_altTensor _, fun i ↦ ?_, fun _ _ it jt ↦ ?_, fun _ jt ↦ ?_⟩
    · have hK_lin :
          (fun j : Fin (m + 1) → Fin d ↦ K i j) =
            ((Nat.factorial (q' + 1) : ℝ))⁻¹ •
              ∑ σ : Equiv.Perm (Fin (q' + 1)),
                (((Equiv.Perm.sign σ : ℤ) : ℝ) * w (fun s ↦ i (σ s.succ))) •
                  (fun j : Fin (m + 1) → Fin d ↦ T_lift (Fin.cons (i (σ 0)) j)) := by
        ext j
        simp only [K, antisymmetrize_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          Function.comp_apply]
        congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by ring
      rw [hK_lin]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦
        Submodule.smul_mem _ _ (slice_mem_tracelessSymTensor hT_lift_mem (i (σ 0))))
    · have hcast_i : ∀ a : Fin d,
          ((Fin.cons a it) ∘ Fin.cast (by omega : q' + 1 = (q' + 1 - 1) + 1)) = Fin.cons a it :=
        fun _ ↦ rfl
      have hcast_j : ∀ a : Fin d,
          ((Fin.cons a jt) ∘ Fin.cast (by omega : m + 1 = (m + 1 - 1) + 1)) = Fin.cons a jt :=
        fun _ ↦ rfl
      simp_rw [hcast_i, hcast_j]
      simp only [K, antisymmetrize_apply, Function.comp_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      suffices hσ_zero : ∀ σ : Equiv.Perm (Fin (q' + 1)),
          (∑ a : Fin d,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (w (fun s ↦ (Fin.cons a it : Fin (q' + 1) → Fin d) (σ s.succ)) *
                T_lift (Fin.cons ((Fin.cons a it : Fin (q' + 1) → Fin d) (σ 0))
                  (Fin.cons a jt)))) = 0 by
        simp [hσ_zero]
      intro σ
      by_cases hσ0 : σ 0 = 0
      · have htail_indep : ∀ a : Fin d,
            w (fun s ↦ (Fin.cons a it : Fin (q' + 1) → Fin d) (σ s.succ)) =
              w (fun s ↦ (Fin.cons ⟨0, by omega⟩ it : Fin (q' + 1) → Fin d) (σ s.succ)) := by
          intro a; congr 1; ext s
          have hne0 : σ s.succ ≠ 0 := fun h ↦ Fin.succ_ne_zero s (σ.injective (h.trans hσ0.symm))
          obtain ⟨t, ht⟩ := Fin.exists_succ_eq.2 hne0
          rw [← ht, Fin.cons_succ, Fin.cons_succ]
        simp_rw [htail_indep, hσ0, Fin.cons_zero]
        have htr0 := congrFun (mem_tracelessSymTensor_add_two_iff.1 hT_lift_mem).2 jt
        simp only [traceContract_apply, Pi.zero_apply] at htr0
        have hpull :
            (∑ a : Fin d,
                ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                  (w (fun s ↦ (Fin.cons ⟨0, by omega⟩ it : Fin (q' + 1) → Fin d) (σ s.succ)) *
                    T_lift (Fin.cons a (Fin.cons a jt)))) =
              (((Equiv.Perm.sign σ : ℤ) : ℝ) *
                w (fun s ↦ (Fin.cons ⟨0, by omega⟩ it : Fin (q' + 1) → Fin d) (σ s.succ))) *
                ∑ a : Fin d, T_lift (Fin.cons a (Fin.cons a jt)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hpull, htr0, mul_zero]
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hsymm0 : σ.symm 0 ≠ 0 := fun h ↦ hσ0 ((Equiv.eq_symm_apply σ).1 h.symm)
        obtain ⟨s₀, hs₀⟩ := Fin.exists_succ_eq.2 hsymm0
        have hσ_s₀ : σ s₀.succ = 0 := by rw [hs₀, Equiv.apply_symm_apply]
        by_cases ha2 : (a : ℕ) < 2
        · have hw0 : w (fun s ↦ (Fin.cons a it : Fin (q' + 1) → Fin d) (σ s.succ)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
            dsimp only
            simp only [hσ_s₀, Fin.cons_zero]
            have hne : (a : ℕ) ≠ (s₀ : ℕ) + 2 := by omega
            simp [hne]
          rw [hw0, zero_mul, mul_zero]
        · have hT0 :
              T_lift (Fin.cons ((Fin.cons a it : Fin (q' + 1) → Fin d) (σ 0))
                (Fin.cons a jt)) = 0 := by
            have hnot : ¬ ∀ r : Fin (m + 2),
                ((Fin.cons ((Fin.cons a it : Fin (q' + 1) → Fin d) (σ 0))
                  (Fin.cons a jt) : Fin (m + 2) → Fin d) r : ℕ) < 2 :=
              fun hall ↦ ha2 (hall 1)
            exact dite_eq_right hnot
          rw [hT0, mul_zero, mul_zero]
    · have hcast_j : ∀ b : Fin d,
          ((Fin.cons b jt) ∘ Fin.cast (by omega : m + 1 = (m + 1 - 1) + 1)) = Fin.cons b jt :=
        fun _ ↦ rfl
      simp_rw [hcast_j]
      let G : Tensor d (q' + 2) := fun v ↦
        w (fun r : Fin q' ↦ v r.succ.succ) * T_lift (Fin.cons (v 1) (Fin.cons (v 0) jt))
      have hG_anti : antisymmetrize G = 0 := by
        let sw : Equiv.Perm (Fin (q' + 2)) := Equiv.swap 0 1
        have hsw_sgn : Equiv.Perm.sign sw = -1 :=
          Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by simp))
        have hG_sw : (fun v : Fin (q' + 2) → Fin d ↦ G (v ∘ sw)) = G := by
          ext u
          dsimp only [G, Function.comp_apply]
          have hw_eq : (fun r : Fin q' ↦ u (sw r.succ.succ)) = fun r ↦ u r.succ.succ := by
            ext r
            have h0 : r.succ.succ ≠ (0 : Fin (q' + 2)) := Fin.succ_ne_zero _
            have h1 : r.succ.succ ≠ (1 : Fin (q' + 2)) := fun h ↦
              Fin.succ_ne_zero r (Fin.succ_injective _ h)
            rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
          have h01 : sw 0 = 1 := Equiv.swap_apply_left 0 1
          have h10 : sw 1 = 0 := Equiv.swap_apply_right 0 1
          rw [hw_eq, h01, h10]
          congr 1
          have hT_sym := (tracelessSymTensor_le_symTensor d (m + 2) hT_lift_mem)
            (Equiv.swap 0 1) (Fin.cons (u 1) (Fin.cons (u 0) jt))
          have hcons_sw :
              (Fin.cons (u 1) (Fin.cons (u 0) jt) : Fin (m + 2) → Fin d) ∘ Equiv.swap 0 1 =
                Fin.cons (u 0) (Fin.cons (u 1) jt) :=
            funext fun x ↦ Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) x
          rwa [hcons_sw] at hT_sym
        have hanti_neg := antisymmetrize_comp_perm G sw
        rw [hG_sw, hsw_sgn] at hanti_neg
        ext v
        have hv := congrFun hanti_neg v
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
          one_smul, Pi.neg_apply] at hv
        simp only [Pi.zero_apply]; linarith
      let τExt : Equiv.Perm (Fin (q' + 1)) → Equiv.Perm (Fin (q' + 2)) := fun τ ↦
        { toFun := Fin.cases 0 (fun s ↦ (τ s).succ)
          invFun := Fin.cases 0 (fun s ↦ (τ.symm s).succ)
          left_inv := fun z ↦ Fin.cases rfl (fun s ↦ by simp) z
          right_inv := fun z ↦ Fin.cases rfl (fun s ↦ by simp) z }
      have hK_sum :
          (fun v : Fin (q' + 2) → Fin d ↦ K (fun s ↦ v s.succ) (Fin.cons (v 0) jt)) =
            ((Nat.factorial (q' + 1) : ℝ))⁻¹ •
              ∑ τ : Equiv.Perm (Fin (q' + 1)),
                ((Equiv.Perm.sign τ : ℤ) : ℝ) •
                  (fun v : Fin (q' + 2) → Fin d ↦ G (v ∘ τExt τ)) := by
        ext v
        simp only [K, antisymmetrize_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          Function.comp_apply]
        congr 1
      rw [hK_sum, map_smul, map_sum]
      have hterm0 : ∀ τ : Equiv.Perm (Fin (q' + 1)),
          antisymmetrize (((Equiv.Perm.sign τ : ℤ) : ℝ) •
            (fun v : Fin (q' + 2) → Fin d ↦ G (v ∘ τExt τ))) = 0 := fun τ ↦ by
        rw [map_smul, antisymmetrize_comp_perm, hG_anti, smul_zero, smul_zero]
      simp [hterm0]
  · have hT₂_ex : ∃ u : Fin (m + 2) → Fin 2, T₂ u ≠ 0 := by
      by_contra hall; push Not at hall; exact hT₂_ne (funext hall)
    obtain ⟨u, hu⟩ := hT₂_ex
    let i₀ : Fin (q' + 1) → Fin d :=
      Fin.cons ⟨(u 0 : ℕ), by omega⟩ (fun s : Fin q' ↦ ⟨(s : ℕ) + 2, by omega⟩)
    let j₀ : Fin (m + 1) → Fin d := fun r ↦ ⟨(u r.succ : ℕ), by omega⟩
    intro hK0
    have hval := congrFun (congrFun hK0 i₀) j₀
    simp only [K, antisymmetrize_apply, Pi.zero_apply] at hval
    have honly1 :
        (∑ σ : Equiv.Perm (Fin (q' + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (w (fun s ↦ (i₀ ∘ σ) s.succ) * T_lift (Fin.cons ((i₀ ∘ σ) 0) j₀))) =
          T₂ u := by
      rw [Finset.sum_eq_single 1]
      · have hw1 : w (fun s ↦ i₀ s.succ) = 1 :=
          Finset.prod_eq_one fun s _ ↦ by simp [i₀]
        have hT1 : T_lift (Fin.cons (i₀ 0) j₀) = T₂ u := by
          have hall : ∀ r : Fin (m + 2),
              ((Fin.cons (i₀ 0) j₀ : Fin (m + 2) → Fin d) r : ℕ) < 2 :=
            fun r ↦ Fin.cases (by simpa [i₀] using (u 0).isLt) (fun s ↦ (u s.succ).isLt) r
          dsimp only [T_lift]; rw [dite_eq_left hall]
          congr 1; ext r
          refine Fin.cases rfl (fun _ ↦ rfl) r
        simp [hw1, hT1]
      · intro σ _ hσ1
        by_contra hnz
        have hw_nz : w (fun s ↦ (i₀ ∘ σ) s.succ) ≠ 0 :=
          fun h0 ↦ hnz (by rw [h0, zero_mul, mul_zero])
        have hsucc : ∀ s : Fin q', σ s.succ = s.succ := by
          intro s
          have hs_eq : (i₀ (σ s.succ) : ℕ) = (s : ℕ) + 2 := by
            by_contra hne
            exact hw_nz (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hne]))
          have hne0 : σ s.succ ≠ 0 := by
            intro h0
            rw [h0] at hs_eq
            have hu0 : (i₀ 0 : ℕ) < 2 := by simpa [i₀] using (u 0).isLt
            omega
          obtain ⟨t, ht⟩ := Fin.exists_succ_eq.2 hne0
          rw [← ht] at hs_eq ⊢
          have htv : (t : ℕ) + 2 = (s : ℕ) + 2 := by simpa [i₀] using hs_eq
          exact congrArg Fin.succ (Fin.ext (by omega))
        have h00 : σ 0 = 0 := by
          by_contra hne0
          obtain ⟨t, ht⟩ := Fin.exists_succ_eq.2 hne0
          exact absurd (σ.injective ((hsucc t).trans ht)) (Fin.succ_ne_zero t)
        exact hσ1 (Equiv.Perm.ext fun r ↦ Fin.cases h00 hsucc r)
      · intro h1; exact absurd (Finset.mem_univ _) h1
    rw [honly1] at hval
    have hfac : ((Nat.factorial (q' + 1) : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    exact hu ((mul_eq_zero.1 hval).resolve_left hfac)

/-- Slicing an antisymmetric $p$-tensor in its first slot yields an antisymmetric
$(p - 1)$-tensor. -/
theorem altTensor_slice_mem {d p : ℕ} (hp : 1 ≤ p) {T : Tensor d p}
    (hT : T ∈ altTensor d p) (j : Fin d) :
    (fun tail : Fin (p - 1) → Fin d ↦
      T ((Fin.cons j tail) ∘ Fin.cast (by omega : p = (p - 1) + 1))) ∈ altTensor d (p - 1) := by
  intro σ tail
  let e : Fin 1 ⊕ Fin (p - 1) ≃ Fin p :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (p - 1) = p))
  let σ' : Equiv.Perm (Fin p) := Equiv.permCongr e ((Equiv.refl (Fin 1)).sumCongr σ)
  have hcomp :
      ((Fin.cons j (tail ∘ σ) : Fin ((p - 1) + 1) → Fin d) ∘
          Fin.cast (by omega : p = (p - 1) + 1)) =
        ((Fin.cons j tail : Fin ((p - 1) + 1) → Fin d) ∘
          Fin.cast (by omega : p = (p - 1) + 1)) ∘ σ' := by
    ext r
    simp only [Function.comp_apply]
    obtain ⟨u, rfl⟩ := e.surjective r
    rcases u with ⟨i1⟩ | s
    · have hi1 : i1 = 0 := Subsingleton.elim _ _
      subst hi1
      have h0l : Fin.cast (by omega : p = (p - 1) + 1) (e (Sum.inl 0)) = 0 :=
        Fin.ext (by simp [e, finSumFinEquiv])
      have h0r : Fin.cast (by omega : p = (p - 1) + 1) (σ' (e (Sum.inl 0))) = 0 :=
        Fin.ext (by simp [σ', e, finSumFinEquiv])
      rw [h0l, h0r, Fin.cons_zero, Fin.cons_zero]
    · have hsl : Fin.cast (by omega : p = (p - 1) + 1) (e (Sum.inr s)) = s.succ :=
        Fin.ext (by simp [e, finSumFinEquiv])
      have hsr : Fin.cast (by omega : p = (p - 1) + 1) (σ' (e (Sum.inr s))) = (σ s).succ :=
        Fin.ext (by simp [σ', e, finSumFinEquiv])
      rw [hsl, hsr, Fin.cons_succ, Fin.cons_succ]; rfl
  have hsgn : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
    simp [σ', Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  dsimp only
  rw [hcomp, hT σ' _, hsgn]

/-- Intrinsic rank-1 `GaussKernel` for $p$-form electrodynamics, mapping the
$\dim(\square^{\wedge p})$ basis coordinates of $E(x) \in \square^{\wedge p}$ to the
$\dim(\square^{\wedge(p-1)})$ basis coordinates of
$\rho(x) = \partial^j E_{j\dots}(x) \in \square^{\wedge(p-1)}$. For $p = 0$ (no Gauss law
indices), this defaults to `0`. -/
noncomputable def pFormKernel (d p : ℕ) :
    GaussKernel d 1 (Module.finrank ℝ (altTensor d p))
      (Module.finrank ℝ (altTensor d (p - 1))) :=
  if hp : 1 ≤ p then
    fun idx a A ↦
      subrepCoordEquiv (altTensor d (p - 1))
        ⟨fun tail ↦ ((Module.finBasis ℝ (altTensor d p)) A).1
            ((Fin.cons (idx 0) tail) ∘ Fin.cast (by omega : p = (p - 1) + 1)),
          altTensor_slice_mem hp ((Module.finBasis ℝ (altTensor d p)) A).2 (idx 0)⟩ a
  else 0

@[simp]
theorem pFormKernel_apply {d p : ℕ} (hp : 1 ≤ p) (idx : Fin 1 → Fin d)
    (a : Fin (Module.finrank ℝ (altTensor d (p - 1))))
    (A : Fin (Module.finrank ℝ (altTensor d p))) :
    pFormKernel d p idx a A =
      subrepCoordEquiv (altTensor d (p - 1))
        ⟨fun tail ↦ ((Module.finBasis ℝ (altTensor d p)) A).1
            ((Fin.cons (idx 0) tail) ∘ Fin.cast (by omega : p = (p - 1) + 1)),
          altTensor_slice_mem hp ((Module.finBasis ℝ (altTensor d p)) A).2 (idx 0)⟩ a := by
  unfold pFormKernel; rw [dite_eq_left hp]

private lemma linearProj_of_submodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) :
    ∃ π : V →ₗ[ℝ] W, ∀ u : W, π u.1 = u := by
  obtain ⟨Q, hQ⟩ := W.exists_isCompl
  refine ⟨LinearMap.linearProjOfIsCompl Q W.subtype Subtype.val_injective (by simpa using hQ), ?_⟩
  intro u
  exact LinearMap.linearProjOfIsCompl_apply_left Q W.subtype Subtype.val_injective
    (by simpa using hQ) u

/-- **Bridge between intrinsic `pFormKernel d p` and `pFormGaussLawOp d p`**: on any $C^1$
antisymmetric $p$-form electric field $E : \mathbb{R}^d \to \square^{\wedge p}$,
`gaussLawOp (pFormKernel d p)` applied to the basis coordinates of $E$ returns the exact basis
coordinates of `pFormGaussLawOp d p E` in $\square^{\wedge(p-1)}$. -/
theorem gaussLawOp_pFormKernel_eq {d p : ℕ} (hp : 1 ≤ p)
    (E : Space d → Tensor d p) (hE_alt : ∀ x : Space d, E x ∈ altTensor d p)
    (hE_smooth : ∀ idx : Fin p → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (x : Space d) (a : Fin (Module.finrank ℝ (altTensor d (p - 1))))
    (hρ_alt : pFormGaussLawOp d p E x ∈ altTensor d (p - 1)) :
    gaussLawOp (pFormKernel d p)
        (fun y ↦ subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩) x a =
      subrepCoordEquiv (altTensor d (p - 1)) ⟨pFormGaussLawOp d p E x, hρ_alt⟩ a := by
  classical
  obtain ⟨πS, hπS⟩ := linearProj_of_submodule (altTensor d (p - 1))
  let φS : Tensor d (p - 1) →ₗ[ℝ] ℝ :=
    (LinearMap.proj a).comp ((subrepCoordEquiv (altTensor d (p - 1))).toLinearMap.comp πS)
  have hφS_eq : ∀ u : altTensor d (p - 1), φS u.1 = subrepCoordEquiv (altTensor d (p - 1)) u a :=
    fun u ↦ by simp [φS, hπS u]
  have hφS_expand : ∀ T : Tensor d (p - 1),
      φS T = ∑ tail : Fin (p - 1) → Fin d, φS (Pi.single tail 1) * T tail := by
    intro T
    have hT : T = ∑ tail : Fin (p - 1) → Fin d, T tail • Pi.single tail (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hT, map_sum]
    refine Finset.sum_congr rfl fun tail _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  let idx1 : Fin d ≃ (Fin 1 → Fin d) :=
    { toFun := fun j _ ↦ j
      invFun := fun idx ↦ idx 0
      left_inv := fun _ ↦ rfl
      right_inv := fun idx ↦ funext fun r ↦ by fin_cases r; rfl }
  rw [gaussLawOp_apply]
  have hswap :
      (∑ A : Fin (Module.finrank ℝ (altTensor d p)),
          ∑ idx : Fin 1 → Fin d,
            pFormKernel d p idx a A *
              iteratedPartial d idx
                (fun y ↦ subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A) x) =
        ∑ j : Fin d, ∑ A : Fin (Module.finrank ℝ (altTensor d p)),
          pFormKernel d p ![j] a A *
            partialDeriv d j (fun y ↦ subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A) x := by
    rw [Finset.sum_comm]
    rw [← idx1.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
    have hij : idx1 j = ![j] := funext fun r ↦ by fin_cases r; rfl
    rw [hij]
    simp [iteratedPartial_succ, iteratedPartial_zero]
  rw [hswap]
  have hE_coord_cd : ∀ A : Fin (Module.finrank ℝ (altTensor d p)),
      ContDiff ℝ 1 (fun y ↦ subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A) := by
    intro A
    obtain ⟨πR, hπR⟩ := linearProj_of_submodule (altTensor d p)
    let φR : Tensor d p →ₗ[ℝ] ℝ :=
      (LinearMap.proj A).comp ((subrepCoordEquiv (altTensor d p)).toLinearMap.comp πR)
    have hfun : (fun y ↦ subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A) =
        fun y ↦ ∑ idx : Fin p → Fin d, φR (Pi.single idx 1) * E y idx := by
      ext y
      have hEy : φR (E y) = subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A := by
        simp [φR, hπR ⟨E y, hE_alt y⟩]
      rw [← hEy]
      have hdec : E y = ∑ idx : Fin p → Fin d, E y idx • Pi.single idx (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdec, map_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hfun]
    exact ContDiff.sum fun idx _ ↦ contDiff_const.mul (hE_smooth idx)
  have hsum_j : ∀ j : Fin d,
      (∑ A : Fin (Module.finrank ℝ (altTensor d p)),
          pFormKernel d p ![j] a A *
            partialDeriv d j (fun y ↦ subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A) x) =
        ∑ tail : Fin (p - 1) → Fin d,
          φS (Pi.single tail 1) *
            partialDeriv d j
              (fun y ↦ E y ((Fin.cons j tail) ∘ Fin.cast (by omega : p = (p - 1) + 1))) x := by
    intro j
    have hlin_deriv :
        (∑ A : Fin (Module.finrank ℝ (altTensor d p)),
            pFormKernel d p ![j] a A *
              partialDeriv d j (fun y ↦ subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A) x) =
          partialDeriv d j
            (fun y ↦ ∑ A : Fin (Module.finrank ℝ (altTensor d p)),
              pFormKernel d p ![j] a A *
                subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A) x := by
      rw [partialDeriv_apply, fderiv_fun_sum fun A _ ↦
        ((hE_coord_cd A).differentiable one_ne_zero x).const_mul _, sum_apply]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [fderiv_const_mul ((hE_coord_cd A).differentiable one_ne_zero x), smul_apply,
        smul_eq_mul, partialDeriv_apply]
    have hinner_y : ∀ y : Space d,
        (∑ A : Fin (Module.finrank ℝ (altTensor d p)),
            pFormKernel d p ![j] a A *
              subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A) =
          ∑ tail : Fin (p - 1) → Fin d,
            φS (Pi.single tail 1) *
              E y ((Fin.cons j tail) ∘ Fin.cast (by omega : p = (p - 1) + 1)) := by
      intro y
      let sliceL : altTensor d p →ₗ[ℝ] altTensor d (p - 1) :=
        { toFun := fun u ↦ ⟨fun tail ↦ u.1 ((Fin.cons j tail) ∘ Fin.cast (by omega)),
            altTensor_slice_mem hp u.2 j⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let ψ : altTensor d p →ₗ[ℝ] ℝ :=
        (LinearMap.proj a).comp ((subrepCoordEquiv (altTensor d (p - 1))).toLinearMap.comp sliceL)
      have hterm : ∀ A : Fin (Module.finrank ℝ (altTensor d p)),
          pFormKernel d p ![j] a A * subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A =
            ψ (subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A •
              (Module.finBasis ℝ (altTensor d p)) A) := fun A ↦ by
        rw [map_smul, smul_eq_mul, mul_comm, pFormKernel_apply hp ![j] a A]; rfl
      simp_rw [hterm, ← map_sum]
      have hrec :
          (∑ A : Fin (Module.finrank ℝ (altTensor d p)),
              subrepCoordEquiv (altTensor d p) ⟨E y, hE_alt y⟩ A •
                (Module.finBasis ℝ (altTensor d p)) A) = ⟨E y, hE_alt y⟩ := by
        simp_rw [subrepCoordEquiv_apply]
        exact (Module.finBasis ℝ (altTensor d p)).sum_equivFun ⟨E y, hE_alt y⟩
      rw [hrec]
      change subrepCoordEquiv (altTensor d (p - 1)) (sliceL ⟨E y, hE_alt y⟩) a = _
      rw [← hφS_eq, hφS_expand]
      rfl
    simp_rw [hinner_y] at hlin_deriv
    rw [hlin_deriv, partialDeriv_apply, fderiv_fun_sum fun tail _ ↦
      ((hE_smooth _).differentiable one_ne_zero x).const_mul _, sum_apply]
    refine Finset.sum_congr rfl fun tail _ ↦ ?_
    rw [fderiv_const_mul ((hE_smooth _).differentiable one_ne_zero x), smul_apply,
      smul_eq_mul, partialDeriv_apply]
  simp_rw [hsum_j]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [← hφS_eq ⟨pFormGaussLawOp d p E x, hρ_alt⟩, hφS_expand]
  refine Finset.sum_congr rfl fun tail _ ↦ ?_
  dsimp only
  rw [pFormGaussLawOp_apply, dite_eq_left hp]

/-- **Hyper-fractonicity of $p$-form electrodynamics for all $2 \le p \le d$**: the intrinsic
Gauss-law kernel `pFormKernel d p` admits conserved Cartan hook moments of arbitrarily high degree
$l$, hence satisfies `IsHyperFractonic (pFormKernel d p)`. -/
theorem isHyperFractonic_pFormKernel {d p : ℕ} (hp : 2 ≤ p) (hd : p ≤ d) :
    IsHyperFractonic (pFormKernel d p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [isHyperFractonic_iff]
  intro L
  let l := max L 1
  have hl_pos : 1 ≤ l := le_max_right L 1
  have hq_pos : 1 ≤ q + 1 := Nat.succ_pos q
  have hqd : (q + 1) + 1 ≤ d := hd
  obtain ⟨K, hK_mem, hK_ne⟩ := exists_ne_zero_mem_cartanHookSubmodule hq_pos hqd hl_pos
  have hK_ex : ∃ i₀ j₀, K i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hK_ne (funext fun i ↦ funext fun j ↦ hall i j)
  obtain ⟨i₀, j₀, hK_ne0⟩ := hK_ex
  let ℓ : (Fin l → Fin d) → Tensor d (q + 1) →ₗ[ℝ] ℝ := fun j ↦
    { toFun := fun T ↦ ∑ i : Fin (q + 1) → Fin d, K i j * T i
      map_add' := fun T₁ T₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c T ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  let P : (Fin l → Fin d) → Fin (Module.finrank ℝ (altTensor d (q + 2 - 1))) → ℝ :=
    fun j a ↦ dualCoordVec (altTensor d (q + 2 - 1)) (ℓ j) a
  refine ⟨l, le_max_left L 1, P, ?_⟩
  rw [isConservedMomentProjector_iff]
  refine ⟨fun a ↦ ?_, ?_, fun E_coord hEs hEc ↦ ?_⟩
  · intro σ idx
    simp only [P, dualCoordVec_apply, ℓ, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow := (mem_cartanHookSubmodule_iff.1 hK_mem).2.1 i
    exact congrArg (· * _) (tracelessSymTensor_le_symTensor d l hrow σ idx)
  · have hu_mem : (fun i : Fin (q + 1) → Fin d ↦ K i j₀) ∈ altTensor d (q + 2 - 1) :=
      (mem_cartanHookSubmodule_iff.1 hK_mem).1 j₀
    have hpos : 0 < ℓ j₀ (fun i ↦ K i j₀) := by
      change 0 < ∑ i : Fin (q + 1) → Fin d, K i j₀ * K i j₀
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.2 hK_ne0⟩
    obtain ⟨a₀, ha₀⟩ := exists_dualCoordVec_ne_zero (altTensor d (q + 2 - 1)) (ℓ j₀)
      ⟨fun i ↦ K i j₀, hu_mem, hpos.ne'⟩
    exact ⟨j₀, a₀, ha₀⟩
  · let E_alt : Space d → Tensor d (q + 2) :=
      fun x ↦ ((subrepCoordEquiv (altTensor d (q + 2))).symm (E_coord x)).1
    have hE_alt_mem : ∀ x : Space d, E_alt x ∈ altTensor d (q + 2) :=
      fun x ↦ ((subrepCoordEquiv (altTensor d (q + 2))).symm (E_coord x)).2
    have hE_alt_expand : ∀ idx x,
        E_alt x idx = ∑ A : Fin (Module.finrank ℝ (altTensor d (q + 2))),
          E_coord x A * ((Module.finBasis ℝ (altTensor d (q + 2))) A).1 idx := by
      intro idx x
      dsimp only [E_alt]
      have hb :
          (subrepCoordEquiv (altTensor d (q + 2))).symm (E_coord x) =
            ∑ A, E_coord x A • (Module.finBasis ℝ (altTensor d (q + 2))) A := by
        rw [LinearEquiv.symm_apply_eq]
        ext A
        rw [subrepCoordEquiv_apply,
          ← (Module.finBasis ℝ (altTensor d (q + 2))).equivFun_symm_apply (E_coord x),
          LinearEquiv.apply_symm_apply]
      rw [hb, Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun A _ ↦ rfl
    have hE_alt_smooth : ∀ idx, ContDiff ℝ 1 (fun x ↦ E_alt x idx) := fun idx ↦ by
      have hfn : (fun x ↦ E_alt x idx) = fun x ↦ ∑ A,
          ((Module.finBasis ℝ (altTensor d (q + 2))) A).1 idx * E_coord x A :=
        funext fun x ↦ by
          rw [hE_alt_expand idx x]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hfn]
      exact ContDiff.sum fun A _ ↦ contDiff_const.mul (hEs A)
    have hE_alt_supp : ∀ idx, HasCompactSupport (fun x ↦ E_alt x idx) := fun idx ↦ by
      have hfn : (fun x ↦ E_alt x idx) = ∑ A, fun x ↦
          ((Module.finBasis ℝ (altTensor d (q + 2))) A).1 idx * E_coord x A :=
        funext fun x ↦ by
          rw [hE_alt_expand idx x, Finset.sum_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hfn]
      exact HasCompactSupport.finset_sum fun A _ ↦ (hEc A).comp_left (mul_zero _)
    have hcoord_back :
        (fun y ↦ subrepCoordEquiv (altTensor d (q + 2)) ⟨E_alt y, hE_alt_mem y⟩) = E_coord := by
      ext y A
      have hsub : (⟨E_alt y, hE_alt_mem y⟩ : altTensor d (q + 2)) =
          (subrepCoordEquiv (altTensor d (q + 2))).symm (E_coord y) := rfl
      rw [hsub, LinearEquiv.apply_symm_apply]
    have hρ_alt : ∀ x : Space d, pFormGaussLawOp d (q + 2) E_alt x ∈ altTensor d (q + 2 - 1) := by
      intro x σ tail
      simp only [pFormGaussLawOp_apply, Nat.le_add_left, ↓reduceDIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hslice_eq :
          (fun y ↦ E_alt y
              ((Fin.cons j (tail ∘ σ)) ∘ Fin.cast (by omega : q + 2 = (q + 2 - 1) + 1))) =
            fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              E_alt y ((Fin.cons j tail) ∘ Fin.cast (by omega : q + 2 = (q + 2 - 1) + 1)) :=
        funext fun y ↦ altTensor_slice_mem (by omega : 1 ≤ q + 2) (hE_alt_mem y) j σ tail
      rw [hslice_eq, partialDeriv_apply,
        fderiv_const_mul ((hE_alt_smooth _).differentiable one_ne_zero x),
        smul_apply, smul_eq_mul, partialDeriv_apply]
    have hbridge : ∀ x a,
        gaussLawOp (pFormKernel d (q + 2)) E_coord x a =
          subrepCoordEquiv (altTensor d (q + 2 - 1))
            ⟨pFormGaussLawOp d (q + 2) E_alt x, hρ_alt x⟩ a :=
      fun x a ↦ by
        rw [← hcoord_back]
        exact gaussLawOp_pFormKernel_eq (by omega) E_alt hE_alt_mem hE_alt_smooth x a (hρ_alt x)
    rw [chargeMoment_apply, MeasureTheory.Measure.restrict_univ]
    have hint_aj : ∀ (a : Fin (Module.finrank ℝ (altTensor d (q + 2 - 1)))) (j : Fin l → Fin d),
        MeasureTheory.Integrable
          (fun x : Space d ↦
            coordMonomial j x * gaussLawOp (pFormKernel d (q + 2)) E_coord x a) := by
      intro a j
      have hmon : Continuous (coordMonomial j) := by
        rw [coordMonomial_eq_polyToField]; exact (differentiable_polyToField _).continuous
      have hcont := hmon.mul (continuous_gaussLawOp (pFormKernel d (q + 2)) hEs a)
      exact hcont.integrable_of_hasCompactSupport
        (hasCompactSupport_gaussLawOp (pFormKernel d (q + 2)) hEc a).mul_left
    have hpull : ∀ a j,
        P j a *
            (∫ x : Space d,
              coordMonomial j x * gaussLawOp (pFormKernel d (q + 2)) E_coord x a) =
          ∫ x : Space d,
            P j a * (coordMonomial j x * gaussLawOp (pFormKernel d (q + 2)) E_coord x a) :=
      fun a j ↦ (MeasureTheory.integral_const_mul _ _).symm
    simp_rw [hpull]
    have hint_P : ∀ a j,
        MeasureTheory.Integrable
          (fun x : Space d ↦
            P j a * (coordMonomial j x * gaussLawOp (pFormKernel d (q + 2)) E_coord x a)) :=
      fun a j ↦ (hint_aj a j).const_mul (P j a)
    have hinner_a : ∀ a,
        (∑ j, ∫ x : Space d,
            P j a * (coordMonomial j x * gaussLawOp (pFormKernel d (q + 2)) E_coord x a)) =
          ∫ x : Space d, ∑ j,
            P j a * (coordMonomial j x * gaussLawOp (pFormKernel d (q + 2)) E_coord x a) :=
      fun a ↦ (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_P a j).symm
    have hsum_rew :
        (∫ x : Space d,
            ∑ a, ∑ j,
              P j a * (coordMonomial j x * gaussLawOp (pFormKernel d (q + 2)) E_coord x a)) =
          ∫ x : Space d,
            ∑ i : Fin (q + 1) → Fin d, ∑ j : Fin l → Fin d,
              K i j * coordMonomial j x * pFormGaussLawOp d (q + 2) E_alt x i := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcol : ∀ a,
          P j a * (coordMonomial j x * gaussLawOp (pFormKernel d (q + 2)) E_coord x a) =
            coordMonomial j x *
              (dualCoordVec (altTensor d (q + 2 - 1)) (ℓ j) a *
                subrepCoordEquiv (altTensor d (q + 2 - 1))
                  ⟨pFormGaussLawOp d (q + 2) E_alt x, hρ_alt x⟩ a) := fun a ↦ by
        rw [hbridge x a]; dsimp only [P]; ring
      simp_rw [hcol, ← Finset.mul_sum, sum_dualCoordVec_mul_subrepCoordEquiv]
      change coordMonomial j x *
          ∑ i : Fin (q + 1) → Fin d, K i j * pFormGaussLawOp d (q + 2) E_alt x i = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcons_cartan :=
      pForm_conserved_cartanHook_moments hK_mem E_alt hE_alt_mem hE_alt_smooth hE_alt_supp
    have hmain_eq :
        (∑ a, ∑ j, ∫ x : Space d,
            P j a * (coordMonomial j x * gaussLawOp (pFormKernel d (q + 2)) E_coord x a)) = 0 := by
      simp_rw [hinner_a]
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_P a j]
      rw [hsum_rew]
      exact hcons_cartan
    exact hmain_eq


end Papers.arxiv_2410_11678
