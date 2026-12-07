module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.DualDiscriminatorPoly
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Dual Discriminator: Main Gröbner Basis Theorems (Theorems 1.3 and 4.6)

This module proves that Algorithm 3 (`dualDiscGB`) outputs a `degLex` Gröbner basis of the
combinatorial ideal `C.combinatorialIdeal` (`dualDiscGB_isGroebnerBasis`), establishing Theorem 1.3
(`thm_main_dualdisc`, `main.tex:120–123`) and Theorem 4.6 (`thm_majority_maintheorem`,
`main.tex:1089–1092`).

## Main results

* `Papers.arxiv_2410_22102.dualDiscGB_isGroebnerBasis`: algebraic correctness of Algorithm 3.
* `Papers.arxiv_2410_22102.thm_main_dualdisc`: Theorem 1.3 (`thm:main_dualdisc`).
* `Papers.arxiv_2410_22102.thm_majority_maintheorem`: Theorem 4.6 (`thm:majority_maintheorem`).
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open Cslib.Complexity Turing.MultiTapeTM

section DualDiscMainTheorem

private theorem getLastD_eq_getLast_of_ne_nil {α : Type*} {l : List α} {d : α} (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton _ _ _ => simp

private theorem two_fan_unique_right {α β : Type*} {S₁ : Set α} {S₂ : Set β} {R : Set (α × β)}
    (hsub : ∀ p ∈ R, p.1 ∈ S₁ ∧ p.2 ∈ S₂) (hnc : R ≠ S₁ ×ˢ S₂)
    (hpick₁ : ∀ a : α, ∃ x ∈ S₁, x ≠ a) (hpick₂ : ∀ b : β, ∃ y ∈ S₂, y ≠ b)
    {a₁ a₂ : α} {b₁ b₂ : β} (hf₁ : R = ({a₁} ×ˢ S₂) ∪ (S₁ ×ˢ {b₁}))
    (hf₂ : R = ({a₂} ×ˢ S₂) ∪ (S₁ ×ˢ {b₂})) : b₁ = b₂ := by
  obtain ⟨u, hu, hua₁⟩ := hpick₁ a₁
  by_cases hua₂ : u = a₂
  · subst hua₂
    obtain ⟨y, hy, hyb₁⟩ := hpick₂ b₁
    by_cases hyb₂ : y = b₂
    · subst hyb₂; exfalso; apply hnc; ext ⟨w, z⟩
      refine ⟨fun h ↦ hsub _ h, fun ⟨hw, hz⟩ ↦ ?_⟩
      have haz : (a₁, z) ∈ R := hf₁.symm ▸ Or.inl ⟨rfl, hz⟩
      rw [hf₂] at haz
      rcases haz with ⟨he, _⟩ | ⟨_, hzy⟩
      · exact absurd (Set.mem_singleton_iff.1 he).symm hua₁
      · rcases Set.mem_singleton_iff.1 hzy with rfl; rw [hf₂]; exact Or.inr ⟨hw, rfl⟩
    · have huy : (u, y) ∈ R := hf₂.symm ▸ Or.inl ⟨rfl, hy⟩
      rw [hf₁] at huy; exact huy.elim (fun h ↦ absurd (Set.mem_singleton_iff.1 h.1) hua₁)
        (fun h ↦ absurd (Set.mem_singleton_iff.1 h.2) hyb₁)
  · have hub : (u, b₁) ∈ R := hf₁.symm ▸ Or.inr ⟨hu, rfl⟩
    rw [hf₂] at hub
    exact Set.mem_singleton_iff.1 ((hub.resolve_left fun h ↦ hua₂ (Set.mem_singleton_iff.1 h.1)).2)

private theorem eval_eval₂_C_eq_of_support {σ : Type*} (w : σ → ℚ)
    (subFn : σ → MvPolynomial σ ℚ) (u : σ → ℚ) (r : MvPolynomial σ ℚ)
    (h : ∀ γ ∈ r.support, ∀ p ∈ γ.support, eval w (subFn p) = u p) :
    eval w (eval₂ MvPolynomial.C subFn r) = eval u r := by
  rw [eval_eval₂, r.as_sum, eval₂_sum, map_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [eval₂_monomial, eval_monomial, RingHom.comp_apply, eval_C]
  exact congrArg (r.coeff γ * ·) (Finset.prod_congr rfl fun p hp ↦ congrArg (· ^ γ p) (h γ hγ p hp))

private theorem eval₂_sub_filter_eq {n : ℕ} (inKR : Fin n → Prop) [DecidablePred inKR]
    (w : Fin n → ℚ) (rem : MvPolynomial (Fin n) ℚ) :
    eval₂ MvPolynomial.C (fun p ↦ if inKR p then X p else MvPolynomial.C (w p)) rem =
      ∑ γ ∈ rem.support, monomial (γ.filter inKR)
        (rem.coeff γ * (γ.filter (fun p ↦ ¬ inKR p)).prod fun p e ↦ w p ^ e) := by
  let subFn : Fin n → MvPolynomial (Fin n) ℚ := fun p ↦ if inKR p then X p else MvPolynomial.C (w p)
  conv_lhs => rw [rem.as_sum]
  rw [eval₂_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  set γK := γ.filter inKR; set γO := γ.filter (fun p ↦ ¬ inKR p)
  have hflt : ∀ (pr : Fin n → Prop) [DecidablePred pr] {p}, p ∈ (γ.filter pr).support → pr p := by
    intro pr _ p hp; rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hp
    by_cases h : pr p
    · exact h
    · exact absurd (by simp [h] : (if pr p then γ p else 0) = 0) hp
  have hsum : γK + γO = γ := by ext p; by_cases h : inKR p <;> simp [γK, γO]
  conv_lhs => rw [← hsum]
  rw [eval₂_monomial, @Finsupp.prod_add_index' (Fin n) ℕ (MvPolynomial (Fin n) ℚ) _ _ γK γO
    (fun p e ↦ subFn p ^ e) (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  have hpK : γK.prod (fun p e ↦ subFn p ^ e) = monomial γK 1 := by
    rw [show γK.prod (fun p e ↦ subFn p ^ e) = γK.prod (fun p e ↦ (X p : MvPolynomial _ ℚ) ^ e)
      from Finset.prod_congr rfl fun p hp ↦ by
        dsimp only [subFn]; rw [ite_eq_left (hflt inKR hp)], Finsupp.prod, ← prod_X_pow_eq_monomial]
  have hpO : γO.prod (fun p e ↦ subFn p ^ e) = MvPolynomial.C (γO.prod fun p e ↦ w p ^ e) := by
    rw [show γO.prod (fun p e ↦ subFn p ^ e) = γO.prod (fun p e ↦ MvPolynomial.C (w p ^ e))
      from Finset.prod_congr rfl fun p hp ↦ by
        dsimp only [subFn]; rw [ite_eq_right (hflt (fun q ↦ ¬ inKR q) hp), map_pow],
      Finsupp.prod, ← map_prod, ← Finsupp.prod]
  rw [hpK, hpO, mul_comm (monomial γK 1), ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, hsum]

private theorem exists_degree_le_of_eq_linComb {n : ℕ} {B : Set (MvPolynomial (Fin n) ℚ)}
    {f : MvPolynomial (Fin n) ℚ} (hf0 : f ≠ 0) (q : B →₀ MvPolynomial (Fin n) ℚ)
    (hfq : f = Finsupp.linearCombination (MvPolynomial (Fin n) ℚ) (fun b : B ↦ b.1) q)
    (hqdeg : ∀ b : B, _root_.MonomialOrder.degLex.toSyn
      (_root_.MonomialOrder.degLex.degree (b.1 * q b)) ≤
      _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)) :
    ∃ b ∈ B, b ≠ 0 ∧ _root_.MonomialOrder.degLex.degree b ≤
      _root_.MonomialOrder.degLex.degree f := by
  let df := _root_.MonomialOrder.degLex.degree f
  have hc : (Finsupp.linearCombination (MvPolynomial (Fin n) ℚ) (fun b : B ↦ b.1) q).coeff df ≠ 0 :=
    hfq ▸ _root_.MonomialOrder.leadingCoeff_ne_zero_iff.2 hf0
  rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum] at hc
  obtain ⟨b, _, hcb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [smul_eq_mul] at hcb
  have hqb : q b ≠ 0 := fun h0 ↦ hcb (by simp [h0])
  have hbz : b.1 ≠ 0 := fun h0 ↦ hcb (by simp [h0])
  have hdp : _root_.MonomialOrder.degLex.toSyn df ≤
      _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree (q b * b.1)) :=
    _root_.MonomialOrder.degLex.le_degree (mem_support_iff.2 hcb)
  rw [mul_comm] at hdp
  have heq := _root_.MonomialOrder.degLex.toSyn.injective (le_antisymm (hqdeg b) hdp)
  rw [_root_.MonomialOrder.degLex.degree_mul hbz hqb] at heq
  exact ⟨b.1, b.2, hbz, heq ▸ le_self_add⟩

private theorem false_of_rem_cls_decomp {D : Finset ℚ} {Γ : Language D} (C : Instance Γ)
    (net : RawNet) (hsol_ne : C.solutions.Nonempty)
    (hpc : IsPathConsistentNetwork (netRel (D := D) C.numVars net))
    (hdom_eq : ∀ p : Fin C.numVars, (netDom (D := D) C.numVars net p).Nonempty ∧
      netDom (D := D) C.numVars net p = {x | ∃ φ ∈ C.solutions, φ p = x})
    (hrel_eq : ∀ p q : Fin C.numVars,
      IsBinaryPolymorphism (dualDiscriminator : (Fin 3 → D) → D) (netRel C.numVars net p q) ∧
      netRel C.numVars net p q = {pr | ∃ φ ∈ C.solutions, φ p = pr.1 ∧ φ q = pr.2})
    (hsol : ∀ φ : Fin C.numVars → D,
      φ ∈ C.solutions ↔ ∀ p q : Fin C.numVars, (φ p, φ q) ∈ netRel C.numVars net p q)
    {t : ℕ} (allReps : List (List ℕ)) (clsVars clsReps : Fin t → List ℕ)
    (hclsReps_eq : ∀ α : Fin t, allReps.getD α.1 [] = clsReps α ∧ clsReps α ≠ [] ∧
      (clsReps α).Pairwise (· < ·) ∧ (∀ y ∈ clsReps α, y ∈ clsVars α ∧ y < C.numVars) ∧
      (∀ p ∈ clsVars α, p < C.numVars ∧ 2 ≤ (netDomIndices C.numVars D.card net p).length) ∧
      (∀ p ∈ clsVars α, ∀ q ∈ clsVars α, ∀ (hp : p < C.numVars) (hq : q < C.numVars),
        IsPermutationBinaryRel (netRel (D := D) C.numVars net ⟨p, hp⟩ ⟨q, hq⟩)))
    (hcls_sep : ∀ (α β : Fin t), α ≠ β → ∀ (p) (hp : p ∈ clsVars α) (q) (hq : q ∈ clsVars β),
      p ≠ q ∧ ¬IsPermutationBinaryRel (netRel (D := D) C.numVars net
        ⟨p, ((hclsReps_eq α).2.2.2.2.1 p hp).1⟩ ⟨q, ((hclsReps_eq β).2.2.2.2.1 q hq).1⟩))
    (hcross_dich : ∀ (α β : Fin t), α ≠ β → ∀ (p) (hp : p ∈ clsVars α) (q) (hq : q ∈ clsVars β),
      IsCompleteBinaryRel (netRel (D := D) C.numVars net
        ⟨p, ((hclsReps_eq α).2.2.2.2.1 p hp).1⟩ ⟨q, ((hclsReps_eq β).2.2.2.2.1 q hq).1⟩) ∨
      IsTwoFanBinaryRel (netRel (D := D) C.numVars net
        ⟨p, ((hclsReps_eq α).2.2.2.2.1 p hp).1⟩ ⟨q, ((hclsReps_eq β).2.2.2.2.1 q hq).1⟩))
    (hcls_cov : ∀ q : Fin C.numVars, 2 ≤ (netDomIndices C.numVars D.card net q.1).length →
      ∃ δ : Fin t, q.1 ∈ clsVars δ) {rem : MvPolynomial (Fin C.numVars) ℚ} (hrem_nz : rem ≠ 0)
    (hrem_mem : rem ∈ C.combinatorialIdeal)
    (hvar_rep : ∀ γ ∈ rem.support, ∀ p ∈ γ.support, ∃ α : Fin t, p.1 ∈ clsReps α)
    (hno_fan : ∀ γ ∈ rem.support, ∀ α β : Fin t, α.1 < β.1 →
      ∀ g ∈ crossTwoFanRawGB (domList D) C.numVars D.card net (clsReps α) (clsReps β),
      ∀ q tl, g = (q, 1) :: tl → ¬rawToMonom C.numVars q ≤ γ) (locB : Fin t → List RawMonom)
    (hlocB_spec : ∀ α : Fin t, [] ∈ locB α ∧
      (∀ γ ∈ rem.support, monomToRaw (restrictMonom (clsReps α) γ) ∈ locB α) ∧
      (∀ Q : MvPolynomial (Fin (clsReps α).length) ℚ, (∀ μ ∈ Q.support, monomToRaw μ ∈ locB α) →
        (∀ v ∈ {v : Fin (clsReps α).length → ℚ | ∃ φ ∈ C.solutions, ∀ i,
          v i = (φ ⟨(clsReps α)[i.1], ((hclsReps_eq α).2.2.2.1 _ (List.getElem_mem i.2)).2⟩ : ℚ)},
          eval v Q = 0) → Q = 0)) : False := by
  classical
  let n := C.numVars; let m := D.card; let dl := domList D
  let clsEmb : ∀ α : Fin t, Fin (clsReps α).length → Fin n := fun α i ↦
    ⟨(clsReps α)[i.1], ((hclsReps_eq α).2.2.2.1 _ (List.getElem_mem i.2)).2⟩
  let locR : ∀ α : Fin t, Set (Fin (clsReps α).length → ℚ) := fun α ↦
    {v | ∃ φ ∈ C.solutions, ∀ i, v i = (φ (clsEmb α i) : ℚ)}
  have hlocR_ne : ∀ α, (locR α).Nonempty := fun α ↦
    let ⟨φ, hφ⟩ := hsol_ne; ⟨fun i ↦ (φ (clsEmb α i) : ℚ), φ, hφ, fun _ ↦ rfl⟩
  have hdom_ne : ∀ p : Fin n, (netDom n net p).Nonempty := fun p ↦ (hdom_eq p).1
  have hmaj : IsMajorityOp (dualDiscriminator : (Fin 3 → D) → D) :=
    isDualDiscriminatorOp_dualDiscriminator.isMajorityOp
  let active : (Fin n →₀ ℕ) → Finset (Fin t) := fun γ ↦
    Finset.univ.filter fun α ↦ ∃ p ∈ γ.support, p.1 ∈ clsReps α
  have hcomp_transfer : ∀ (α β : Fin t) (y₁ y₂ : ℕ) (hy₁ : y₁ ∈ clsVars α)
      (hy₂ : y₂ ∈ clsVars α) (z₁ z₂ : ℕ) (hz₁ : z₁ ∈ clsVars β) (hz₂ : z₂ ∈ clsVars β),
      IsCompleteBinaryRel (netRel (D := D) n net
        ⟨y₁, ((hclsReps_eq α).2.2.2.2.1 y₁ hy₁).1⟩
        ⟨z₁, ((hclsReps_eq β).2.2.2.2.1 z₁ hz₁).1⟩) →
      IsCompleteBinaryRel (netRel (D := D) n net
        ⟨y₂, ((hclsReps_eq α).2.2.2.2.1 y₂ hy₂).1⟩
        ⟨z₂, ((hclsReps_eq β).2.2.2.2.1 z₂ hz₂).1⟩) := by
    intro α β y₁ y₂ hy₁ hy₂ z₁ z₂ hz₁ hz₂ hcomp
    set fy₁ : Fin n := ⟨y₁, ((hclsReps_eq α).2.2.2.2.1 y₁ hy₁).1⟩
    set fy₂ : Fin n := ⟨y₂, ((hclsReps_eq α).2.2.2.2.1 y₂ hy₂).1⟩
    set fz₁ : Fin n := ⟨z₁, ((hclsReps_eq β).2.2.2.2.1 z₁ hz₁).1⟩
    set fz₂ : Fin n := ⟨z₂, ((hclsReps_eq β).2.2.2.2.1 z₂ hz₂).1⟩
    obtain ⟨hf1, hs1⟩ := fstProj_sndProj_netRel hpc fy₁ fz₁
    obtain ⟨hf2, hs2⟩ := fstProj_sndProj_netRel hpc fy₂ fz₂
    rw [isCompleteBinaryRel_iff, hf1, hs1] at hcomp; rw [isCompleteBinaryRel_iff, hf2, hs2]
    ext ⟨a₂, b₂⟩
    refine ⟨fun h ↦ ⟨hpc.fst_diag _ _ a₂ b₂ h, hpc.snd_diag h⟩, fun ⟨ha₂, hb₂⟩ ↦ ?_⟩
    obtain ⟨a₁, ha₁, ha12⟩ := pc_exists_left hpc fy₁ fy₂ ha₂
    obtain ⟨b₁, hb₁, hb12⟩ := pc_exists_left hpc fz₁ fz₂ hb₂
    have hab₁ : (a₁, b₁) ∈ netRel n net fy₁ fz₁ := by rw [hcomp]; exact ⟨ha₁, hb₁⟩
    rw [(hrel_eq fy₁ fz₁).2] at hab₁; obtain ⟨φ, hφ, hφa₁, hφb₁⟩ := hab₁
    dsimp only at hφa₁ hφb₁
    have hφa₂ : φ fy₂ = a₂ := ((hclsReps_eq α).2.2.2.2.2 y₁ hy₁ y₂ hy₂ fy₁.2 fy₂.2).1
      a₁ (φ fy₂) a₂ (hφa₁ ▸ (hsol φ).1 hφ fy₁ fy₂) ha12
    have hφb₂ : φ fz₂ = b₂ := ((hclsReps_eq β).2.2.2.2.2 z₁ hz₁ z₂ hz₂ fz₁.2 fz₂.2).1
      b₁ (φ fz₂) b₂ (hφb₁ ▸ (hsol φ).1 hφ fz₁ fz₂) hb12
    have hgoal := (hsol φ).1 hφ fy₂ fz₂
    rwa [hφa₂, hφb₂] at hgoal
  have hactive_clique : ∀ γ ∈ rem.support, ∀ α ∈ active γ, ∀ β ∈ active γ, α ≠ β →
      ∀ (p : ℕ) (hp : p ∈ clsVars α) (q : ℕ) (hq : q ∈ clsVars β),
        IsCompleteBinaryRel (netRel (D := D) n net
          ⟨p, ((hclsReps_eq α).2.2.2.2.1 p hp).1⟩
          ⟨q, ((hclsReps_eq β).2.2.2.2.1 q hq).1⟩) := by
    suffices hlt_case : ∀ γ ∈ rem.support, ∀ α ∈ active γ, ∀ β ∈ active γ, α.1 < β.1 →
        ∀ (p : ℕ) (hp : p ∈ clsVars α) (q : ℕ) (hq : q ∈ clsVars β),
          IsCompleteBinaryRel (netRel (D := D) n net
            ⟨p, ((hclsReps_eq α).2.2.2.2.1 p hp).1⟩
            ⟨q, ((hclsReps_eq β).2.2.2.2.1 q hq).1⟩) by
      intro γ hγ α hα β hβ hne p hp q hq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hlt_case γ hγ α hα β hβ hlt p hp q hq
      · have hrev := hlt_case γ hγ β hβ α hα hgt q hq p hp
        set fp : Fin n := ⟨p, ((hclsReps_eq α).2.2.2.2.1 p hp).1⟩
        set fq : Fin n := ⟨q, ((hclsReps_eq β).2.2.2.2.1 q hq).1⟩
        obtain ⟨hf1, hs1⟩ := fstProj_sndProj_netRel hpc fq fp
        obtain ⟨hf2, hs2⟩ := fstProj_sndProj_netRel hpc fp fq
        rw [isCompleteBinaryRel_iff, hf1, hs1] at hrev; rw [isCompleteBinaryRel_iff, hf2, hs2]
        ext ⟨x, y⟩
        refine ⟨fun h ↦ ⟨hpc.fst_diag _ _ x y h, hpc.snd_diag h⟩,
          fun ⟨hx, hy⟩ ↦ hpc.symm fq fp y x (by rw [hrev]; exact ⟨hy, hx⟩)⟩
    intro γ hγ α hα β hβ hlt p hp q hq
    obtain ⟨py, hpyγ, hpyR⟩ := (Finset.mem_filter.1 hα).2
    obtain ⟨qz, hqzγ, hqzR⟩ := (Finset.mem_filter.1 hβ).2
    have hpyV : py.1 ∈ clsVars α := ((hclsReps_eq α).2.2.2.1 py.1 hpyR).1
    have hqzV : qz.1 ∈ clsVars β := ((hclsReps_eq β).2.2.2.1 qz.1 hqzR).1
    have hcomp_yz : IsCompleteBinaryRel (netRel (D := D) n net py qz) := by
      rcases hcross_dich α β (fun h ↦ ne_of_lt hlt (congrArg Fin.val h))
        py.1 hpyV qz.1 hqzV with hc | hfan
      · exact hc
      · by_cases hcb : netIsComplete n m net py.1 qz.1 = true
        · exact (netIsComplete_iff hpc hdom_ne py qz).1 hcb
        · exfalso
          have hcf : netIsComplete n m net py.1 qz.1 = false := Bool.eq_false_iff.2 hcb
          obtain ⟨ab, hab⟩ := (netFindTwoFan_spec hpc py qz).2 hfan
          have hne_yz : py.1 ≠ qz.1 :=
            (hcls_sep α β (fun h ↦ ne_of_lt hlt (congrArg Fin.val h)) py.1 hpyV qz.1 hqzV).1
          set gfan := if py.1 < qz.1 then
              rawTwoFanPoly py.1 qz.1 (dl.getD ab.1 0) (dl.getD ab.2 0)
            else rawTwoFanPoly qz.1 py.1 (dl.getD ab.2 0) (dl.getD ab.1 0)
          have hgfan_cross : gfan ∈ crossTwoFanRawGB dl n m net (clsReps α) (clsReps β) := by
            refine List.mem_flatMap.2 ⟨py.1, hpyR, List.mem_filterMap.2 ⟨qz.1, hqzR, ?_⟩⟩
            rw [ite_eq_right (by simp [hcf]), hab]; dsimp only
            rcases lt_or_gt_of_ne hne_yz with h1 | h2
            · rw [ite_eq_left h1]; exact congrArg some (ite_eq_left h1).symm
            · rw [ite_eq_right (not_lt_of_gt h2), ite_eq_left h2]
              exact congrArg some (ite_eq_right (not_lt_of_gt h2)).symm
          have hpy_pos : 1 ≤ γ py := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hpyγ)
          have hqz_pos : 1 ≤ γ qz := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hqzγ)
          have hpair_le : ∀ (u w : Fin n), u ≠ w → 1 ≤ γ u → 1 ≤ γ w →
              rawToMonom n [u.1, w.1] ≤ γ := fun u w huw hu hw v ↦ by
            rw [rawToMonom_apply]
            by_cases h1 : v = u
            · subst h1
              have hne_wu : w.1 ≠ v.1 := fun h ↦ huw (Fin.ext h.symm)
              simpa [hne_wu] using hu
            · by_cases h2 : v = w
              · subst h2
                have hne_uw : u.1 ≠ v.1 := fun h ↦ huw (Fin.ext h)
                simpa [hne_uw] using hw
              · simp [show u.1 ≠ v.1 from fun h ↦ h1 (Fin.ext h.symm),
                  show w.1 ≠ v.1 from fun h ↦ h2 (Fin.ext h.symm)]
          rcases lt_or_gt_of_ne hne_yz with h1 | h2
          · obtain ⟨_, _, ⟨tl, hcons⟩, _⟩ :=
              rawTwoFanPoly_spec h1 qz.2 (dl.getD ab.1 0) (dl.getD ab.2 0)
            exact hno_fan γ hγ α β hlt gfan hgfan_cross [py.1, qz.1] tl
              (by simpa [gfan, h1] using hcons)
              (hpair_le py qz (fun h ↦ hne_yz (congrArg Fin.val h)) hpy_pos hqz_pos)
          · obtain ⟨_, _, ⟨tl, hcons⟩, _⟩ :=
              rawTwoFanPoly_spec h2 py.2 (dl.getD ab.2 0) (dl.getD ab.1 0)
            exact hno_fan γ hγ α β hlt gfan hgfan_cross [qz.1, py.1] tl
              (by simpa [gfan, not_lt_of_gt h2, h2] using hcons)
              (hpair_le qz py (fun h ↦ hne_yz (congrArg Fin.val h.symm)) hqz_pos hpy_pos)
    exact hcomp_transfer α β py.1 p hpyV hp qz.1 q hqzV hq hcomp_yz
  obtain ⟨γ₀, hγ₀, hmax_K⟩ := Finset.exists_max_image rem.support
    (fun γ ↦ (active γ).card) (support_nonempty.2 hrem_nz)
  set K := active γ₀
  let pHead : Fin t → Fin n := fun δ ↦
    let y := (clsReps δ).head (hclsReps_eq δ).2.1
    ⟨y, ((hclsReps_eq δ).2.2.2.1 y (List.head_mem _)).2⟩
  have hpHead_V : ∀ δ : Fin t, (pHead δ).1 ∈ clsVars δ := fun δ ↦
    ((hclsReps_eq δ).2.2.2.1 _ (List.head_mem _)).1
  have hdom_pick_ne : ∀ (δ : Fin t) (a : D), ∃ x ∈ netDom n net (pHead δ), x ≠ a := by
    intro δ a
    have h2 : 2 ≤ (netDomIndices n m net (pHead δ).1).length :=
      ((hclsReps_eq δ).2.2.2.2.1 _ (hpHead_V δ)).2
    have hnd : (netDomIndices n m net (pHead δ).1).Nodup := List.nodup_range.filter _
    cases hl : netDomIndices n m net (pHead δ).1 with
    | nil => simp [hl] at h2
    | cons i₁ rest =>
      cases rest with
      | nil => simp [hl] at h2
      | cons i₂ _ =>
        have hne_i : i₁ ≠ i₂ := by
          rw [hl] at hnd; exact fun h ↦ (List.nodup_cons.1 hnd).1 (by simp [h])
        obtain ⟨h1m, h1d⟩ :=
          (mem_netDomIndices_iff (D := D) (pHead δ) i₁).1 (by rw [hl]; simp)
        obtain ⟨h2m, h2d⟩ :=
          (mem_netDomIndices_iff (D := D) (pHead δ) i₂).1 (by rw [hl]; simp)
        by_cases he : idxToDom (D := D) ⟨i₁, h1m⟩ = a
        · refine ⟨idxToDom ⟨i₂, h2m⟩, h2d, fun he2 ↦ hne_i ?_⟩
          have := congrArg (fun d ↦ (domToIdx d).1) (he.trans he2.symm)
          simpa [domToIdx_idxToDom] using this
        · exact ⟨idxToDom ⟨i₁, h1m⟩, h1d, he⟩
  let F : Finset (Fin t) := Finset.univ.filter fun δ ↦
    δ ∉ K ∧ ∃ α ∈ K, ¬ IsCompleteBinaryRel (netRel (D := D) n net (pHead α) (pHead δ))
  have hfan_of_not_comp : ∀ α ∈ K, ∀ δ : Fin t, δ ∉ K →
      ¬ IsCompleteBinaryRel (netRel (D := D) n net (pHead α) (pHead δ)) →
      ∃ a ∈ netDom n net (pHead α), ∃ b ∈ netDom n net (pHead δ),
        netRel (D := D) n net (pHead α) (pHead δ) =
          ({a} ×ˢ netDom n net (pHead δ)) ∪ (netDom n net (pHead α) ×ˢ {b}) := by
    intro α hα δ hδ hnc
    have hne : α ≠ δ := fun h ↦ hδ (h ▸ hα)
    have hfan := (hcross_dich α δ hne _ (hpHead_V α) _ (hpHead_V δ)).resolve_left hnc
    obtain ⟨a, ha, b, hb, heq⟩ := hfan
    obtain ⟨hf, hs⟩ := fstProj_sndProj_netRel hpc (pHead α) (pHead δ)
    rw [hf] at ha heq; rw [hs] at hb heq; exact ⟨a, ha, b, hb, heq⟩
  have hF_unique_b : ∀ δ ∈ F, ∃ b : D, b ∈ netDom n net (pHead δ) ∧
      (∀ α ∈ K, ∀ x ∈ netDom n net (pHead α), (x, b) ∈ netRel n net (pHead α) (pHead δ)) ∧
      (∃ α ∈ K, ∃ a ∈ netDom n net (pHead α),
        netRel n net (pHead α) (pHead δ) =
          ({a} ×ˢ netDom n net (pHead δ)) ∪ (netDom n net (pHead α) ×ˢ {b})) := by
    intro δ hδ
    obtain ⟨hδK, α₁, hα₁, hnc₁⟩ := (Finset.mem_filter.1 hδ).2
    obtain ⟨a₁, ha₁, b₁, hb₁, hfan₁⟩ := hfan_of_not_comp α₁ hα₁ δ hδK hnc₁
    refine ⟨b₁, hb₁, fun α₂ hα₂ x hx ↦ ?_, ⟨α₁, hα₁, a₁, ha₁, hfan₁⟩⟩
    by_cases hcomp : IsCompleteBinaryRel (netRel (D := D) n net (pHead α₂) (pHead δ))
    · obtain ⟨hf, hs⟩ := fstProj_sndProj_netRel hpc (pHead α₂) (pHead δ)
      rw [isCompleteBinaryRel_iff, hf, hs] at hcomp; rw [hcomp]; exact ⟨hx, hb₁⟩
    · obtain ⟨a₂, _, b₂, _, hfan₂⟩ := hfan_of_not_comp α₂ hα₂ δ hδK hcomp
      have hb_eq : b₁ = b₂ := by
        by_cases h12 : α₁ = α₂
        · subst h12
          obtain ⟨hf, hs⟩ := fstProj_sndProj_netRel hpc (pHead α₁) (pHead δ)
          exact two_fan_unique_right
            (fun pr h ↦ ⟨hpc.fst_diag _ _ pr.1 pr.2 h, hpc.snd_diag h⟩)
            (by rwa [isCompleteBinaryRel_iff, hf, hs] at hnc₁)
            (hdom_pick_ne α₁) (hdom_pick_ne δ) hfan₁ hfan₂
        · -- `α₁ ≠ α₂ ∈ K`, so `netRel (pHead α₁) (pHead α₂)` is COMPLETE!
          obtain ⟨x₁, hx₁, hx1a⟩ := hdom_pick_ne α₁ a₁
          obtain ⟨x₂, hx₂, hx2a⟩ := hdom_pick_ne α₂ a₂
          have hcomp12 := hactive_clique γ₀ hγ₀ α₁ hα₁ α₂ hα₂ h12
            _ (hpHead_V α₁) _ (hpHead_V α₂)
          obtain ⟨hf, hs⟩ := fstProj_sndProj_netRel hpc (pHead α₁) (pHead α₂)
          rw [isCompleteBinaryRel_iff, hf, hs] at hcomp12
          have hx12 : (x₁, x₂) ∈ netRel n net (pHead α₁) (pHead α₂) := by
            rw [hcomp12]; exact ⟨hx₁, hx₂⟩
          rw [(hrel_eq _ _).2] at hx12; obtain ⟨φ, hφ, hφ1, hφ2⟩ := hx12
          have hr1 := (hsol φ).1 hφ (pHead α₁) (pHead δ); rw [hφ1, hfan₁] at hr1
          have hr2 := (hsol φ).1 hφ (pHead α₂) (pHead δ); rw [hφ2, hfan₂] at hr2
          have he1 : φ (pHead δ) = b₁ := Set.mem_singleton_iff.1
            ((hr1.resolve_left fun h ↦ hx1a (Set.mem_singleton_iff.1 h.1)).2)
          have he2 : φ (pHead δ) = b₂ := Set.mem_singleton_iff.1
            ((hr2.resolve_left fun h ↦ hx2a (Set.mem_singleton_iff.1 h.1)).2)
          exact he1.symm.trans he2
      rw [hb_eq, hfan₂]; exact Or.inr ⟨hx, rfl⟩
  let bStar : ∀ δ : Fin t, D := fun δ ↦
    if h : δ ∈ F then (hF_unique_b δ h).choose
    else (hdom_ne (pHead δ)).choose
  have hF_pair : ∀ δ₁ ∈ F, ∀ δ₂ ∈ F,
      (bStar δ₁, bStar δ₂) ∈ netRel n net (pHead δ₁) (pHead δ₂) := by
    intro δ₁ hδ₁ δ₂ hδ₂
    have hs1 := (hF_unique_b δ₁ hδ₁).choose_spec
    have hs2 := (hF_unique_b δ₂ hδ₂).choose_spec
    have hb1_eq : bStar δ₁ = (hF_unique_b δ₁ hδ₁).choose := dite_eq_left hδ₁
    have hb2_eq : bStar δ₂ = (hF_unique_b δ₂ hδ₂).choose := dite_eq_left hδ₂
    rw [hb1_eq, hb2_eq]; obtain ⟨hb1d, _, α₁, hα₁, a₁, ha₁, hfan₁⟩ := hs1
    obtain ⟨_, _, α₂, hα₂, a₂, _, hfan₂⟩ := hs2
    by_cases h12 : α₁ = α₂
    · subst h12
      by_cases ha12 : a₁ = a₂
      · obtain ⟨x, hx, hxa₁⟩ := hdom_pick_ne α₁ a₁
        obtain ⟨φ, hφ, hφx⟩ := Set.ext_iff.1 (hdom_eq (pHead α₁)).2 x |>.1 hx
        have hr1 := (hsol φ).1 hφ (pHead α₁) (pHead δ₁); rw [hφx, hfan₁] at hr1
        have hr2 := (hsol φ).1 hφ (pHead α₁) (pHead δ₂); rw [hφx, hfan₂] at hr2
        have he1 : φ (pHead δ₁) = _ := Set.mem_singleton_iff.1
          ((hr1.resolve_left fun h ↦ hxa₁ (Set.mem_singleton_iff.1 h.1)).2)
        have he2 : φ (pHead δ₂) = _ := Set.mem_singleton_iff.1
          ((hr2.resolve_left fun h ↦ (ha12 ▸ hxa₁) (Set.mem_singleton_iff.1 h.1)).2)
        exact he1 ▸ he2 ▸ (hsol φ).1 hφ (pHead δ₁) (pHead δ₂)
      · have hab₁ : (a₁, (hF_unique_b δ₁ hδ₁).choose) ∈
            netRel n net (pHead α₁) (pHead δ₁) := by
          rw [hfan₁]; exact Or.inl ⟨rfl, hb1d⟩
        rw [(hrel_eq _ _).2] at hab₁; obtain ⟨φ, hφ, hφa, hφb1⟩ := hab₁
        have hr2 := (hsol φ).1 hφ (pHead α₁) (pHead δ₂); rw [hφa, hfan₂] at hr2
        have he2 : φ (pHead δ₂) = _ := Set.mem_singleton_iff.1
          ((hr2.resolve_left fun h ↦ ha12 (Set.mem_singleton_iff.1 h.1)).2)
        have hgoal := (hsol φ).1 hφ (pHead δ₁) (pHead δ₂)
        rwa [hφb1, he2] at hgoal
    · obtain ⟨x₁, hx₁, hx1a⟩ := hdom_pick_ne α₁ a₁
      obtain ⟨x₂, hx₂, hx2a⟩ := hdom_pick_ne α₂ a₂
      have hcomp12 := hactive_clique γ₀ hγ₀ α₁ hα₁ α₂ hα₂ h12
        _ (hpHead_V α₁) _ (hpHead_V α₂)
      obtain ⟨hf, hs⟩ := fstProj_sndProj_netRel hpc (pHead α₁) (pHead α₂)
      rw [isCompleteBinaryRel_iff, hf, hs] at hcomp12
      have hx12 : (x₁, x₂) ∈ netRel n net (pHead α₁) (pHead α₂) := by
        rw [hcomp12]; exact ⟨hx₁, hx₂⟩
      rw [(hrel_eq _ _).2] at hx12; obtain ⟨φ, hφ, hφ1, hφ2⟩ := hx12
      have hr1 := (hsol φ).1 hφ (pHead α₁) (pHead δ₁); rw [hφ1, hfan₁] at hr1
      have hr2 := (hsol φ).1 hφ (pHead α₂) (pHead δ₂); rw [hφ2, hfan₂] at hr2
      have he1 : φ (pHead δ₁) = _ := Set.mem_singleton_iff.1
        ((hr1.resolve_left fun h ↦ hx1a (Set.mem_singleton_iff.1 h.1)).2)
      have he2 : φ (pHead δ₂) = _ := Set.mem_singleton_iff.1
        ((hr2.resolve_left fun h ↦ hx2a (Set.mem_singleton_iff.1 h.1)).2)
      exact he1 ▸ he2 ▸ (hsol φ).1 hφ (pHead δ₁) (pHead δ₂)
  have hpHead_inj : Function.Injective pHead := fun δ₁ δ₂ heq ↦ by
    by_contra hne
    exact (hcls_sep δ₁ δ₂ hne _ (hpHead_V δ₁) _ (hpHead_V δ₂)).1 (congrArg Fin.val heq)
  let Fvars : Finset (Fin n) := F.image pHead
  let x₀ : Fin n → D := fun v ↦
    if h : ∃ δ ∈ F, pHead δ = v then bStar h.choose else (hdom_ne v).choose
  have hx₀_at : ∀ δ ∈ F, x₀ (pHead δ) = bStar δ := fun δ hδ ↦ by
    have hex : ∃ δ' ∈ F, pHead δ' = pHead δ := ⟨δ, hδ, rfl⟩
    simp only [x₀, dite_eq_left hex]; rw [hpHead_inj hex.choose_spec.2]
  obtain ⟨wStar, hwStar_F, hwStar_all⟩ := exists_solution_extending_finset hmaj hpc
    (fun v ↦ hdom_ne v) (fun i j ↦ (hrel_eq i j).1) Fvars x₀ (fun v₁ hv₁ v₂ hv₂ ↦ by
      obtain ⟨δ₁, hδ₁, rfl⟩ := Finset.mem_image.1 hv₁
      obtain ⟨δ₂, hδ₂, rfl⟩ := Finset.mem_image.1 hv₂
      rw [hx₀_at δ₁ hδ₁, hx₀_at δ₂ hδ₂]; exact hF_pair δ₁ hδ₁ δ₂ hδ₂)
  have hwStar_sol : wStar ∈ C.solutions := (hsol wStar).2 hwStar_all
  have hpatch : ∀ (fam : Fin t → Fin n → D), (∀ α ∈ K, fam α ∈ C.solutions) →
      ∃ ψ ∈ C.solutions,
        (∀ α ∈ K, ∀ p : Fin n, p.1 ∈ clsVars α → ψ p = fam α p) ∧
        (∀ p : Fin n, (∀ α ∈ K, p.1 ∉ clsVars α) → ψ p = wStar p) := by
    intro fam hfam
    let ψ : Fin n → D := fun p ↦
      if h : ∃ α ∈ K, p.1 ∈ clsVars α then fam h.choose p else wStar p
    have hψ_in : ∀ α ∈ K, ∀ p : Fin n, p.1 ∈ clsVars α → ψ p = fam α p := by
      intro α hα p hp
      have hex : ∃ α' ∈ K, p.1 ∈ clsVars α' := ⟨α, hα, hp⟩
      simp only [ψ, dite_eq_left hex]
      have heq : hex.choose = α := by
        by_contra hne
        exact (hcls_sep hex.choose α hne p.1 hex.choose_spec.2 p.1 hp).1 rfl
      rw [heq]
    have hψ_out : ∀ p : Fin n, (∀ α ∈ K, p.1 ∉ clsVars α) → ψ p = wStar p := by
      intro p hp
      have hne : ¬ ∃ α ∈ K, p.1 ∈ clsVars α := by rintro ⟨α, hα, hm⟩; exact hp α hα hm
      simp [ψ, hne]
    have hcross_out : ∀ α ∈ K, ∀ p : Fin n, p.1 ∈ clsVars α →
        ∀ q : Fin n, (∀ β ∈ K, q.1 ∉ clsVars β) →
        (fam α p, wStar q) ∈ netRel n net p q := by
      intro α hα p hp q hq
      have hfp : fam α p ∈ netDom n net p := (hsol _).1 (hfam α hα) p p
      have hwq : wStar q ∈ netDom n net q := hwStar_all q q
      set szq := (netDomIndices n m net q.1).length; have hszq_pos : 1 ≤ szq := by
        have hm := (mem_netDomIndices_iff q (domToIdx (wStar q)).1).2
          ⟨(domToIdx (wStar q)).2, by rwa [idxToDom_domToIdx]⟩
        exact List.length_pos_of_mem hm
      by_cases hsz1 : szq = 1
      · -- `|netDom q| = 1`, so `fam α q = wStar q`!
        have hfq : fam α q ∈ netDom n net q := (hsol _).1 (hfam α hα) q q
        have hsame : fam α q = wStar q := by
          have h1 := (mem_netDomIndices_iff q (domToIdx (fam α q)).1).2
            ⟨(domToIdx (fam α q)).2, by rwa [idxToDom_domToIdx]⟩
          have h2 := (mem_netDomIndices_iff q (domToIdx (wStar q)).1).2
            ⟨(domToIdx (wStar q)).2, by rwa [idxToDom_domToIdx]⟩
          cases hl : netDomIndices n m net q.1 with
          | nil => change (netDomIndices n m net q.1).length = 1 at hsz1; simp [hl] at hsz1
          | cons a as =>
            cases as with
            | nil =>
              rw [hl, List.mem_singleton] at h1 h2
              exact (domEquivFin D).injective (Fin.ext (h1.trans h2.symm))
            | cons _ _ =>
              change (netDomIndices n m net q.1).length = 1 at hsz1; simp [hl] at hsz1
        rw [← hsame]; exact (hsol _).1 (hfam α hα) p q
      · -- `|netDom q| ≥ 2`, so `q.1 ∈ clsVars δ` for some `δ ∉ K`!
        have hδ_ex : ∃ δ : Fin t, δ ∉ K ∧ q.1 ∈ clsVars δ :=
          let ⟨δ, hqd⟩ := hcls_cov q (by change 2 ≤ szq; omega); ⟨δ, fun hδK ↦ hq δ hδK hqd, hqd⟩
        obtain ⟨δ, hδK, hqd⟩ := hδ_ex
        by_cases hcomp : IsCompleteBinaryRel (netRel (D := D) n net (pHead α) (pHead δ))
        · have hc_pq := hcomp_transfer α δ _ p.1 (hpHead_V α) hp _ q.1 (hpHead_V δ) hqd hcomp
          obtain ⟨hf, hs⟩ := fstProj_sndProj_netRel hpc p q
          rw [isCompleteBinaryRel_iff, hf, hs] at hc_pq; rw [hc_pq]; exact ⟨hfp, hwq⟩
        · have hδF : δ ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hδK, α, hα, hcomp⟩
          have hw_hd : wStar (pHead δ) = (hF_unique_b δ hδF).choose := by
            rw [hwStar_F _ (Finset.mem_image_of_mem pHead hδF), hx₀_at δ hδF]
            exact dite_eq_left hδF
          have hhd_rel : (fam α (pHead α), wStar (pHead δ)) ∈
              netRel n net (pHead α) (pHead δ) := by
            rw [hw_hd]; exact (hF_unique_b δ hδF).choose_spec.2.1 α hα _
              ((hsol _).1 (hfam α hα) (pHead α) (pHead α))
          rw [(hrel_eq _ _).2] at hhd_rel; obtain ⟨χ, hχ, hχa, hχd⟩ := hhd_rel
          dsimp only at hχa hχd; have hχp : χ p = fam α p :=
            ((hclsReps_eq α).2.2.2.2.2 _ (hpHead_V α) p.1 hp (pHead α).2 p.2).1
              (fam α (pHead α)) (χ p) (fam α p)
              (hχa ▸ (hsol χ).1 hχ (pHead α) p)
              ((hsol _).1 (hfam α hα) (pHead α) p)
          have hχq : χ q = wStar q :=
            ((hclsReps_eq δ).2.2.2.2.2 _ (hpHead_V δ) q.1 hqd (pHead δ).2 q.2).1
              (wStar (pHead δ)) (χ q) (wStar q)
              (hχd ▸ (hsol χ).1 hχ (pHead δ) q) (hwStar_all (pHead δ) q)
          have hgoal := (hsol χ).1 hχ p q
          rwa [hχp, hχq] at hgoal
    refine ⟨ψ, (hsol ψ).2 fun p q ↦ ?_, hψ_in, hψ_out⟩
    by_cases hpK : ∃ α ∈ K, p.1 ∈ clsVars α <;>
      by_cases hqK : ∃ β ∈ K, q.1 ∈ clsVars β
    · obtain ⟨α, hα, hpa⟩ := hpK; obtain ⟨β, hβ, hqb⟩ := hqK
      rw [hψ_in α hα p hpa, hψ_in β hβ q hqb]
      by_cases hαβ : α = β
      · subst hαβ; exact (hsol _).1 (hfam α hα) p q
      · have hcpq := hactive_clique γ₀ hγ₀ α hα β hβ hαβ p.1 hpa q.1 hqb
        obtain ⟨hf, hs⟩ := fstProj_sndProj_netRel hpc p q
        rw [isCompleteBinaryRel_iff, hf, hs] at hcpq; rw [hcpq]
        exact ⟨(hsol _).1 (hfam α hα) p p, (hsol _).1 (hfam β hβ) q q⟩
    · obtain ⟨α, hα, hpa⟩ := hpK; push Not at hqK
      rw [hψ_in α hα p hpa, hψ_out q hqK]; exact hcross_out α hα p hpa q hqK
    · obtain ⟨β, hβ, hqb⟩ := hqK; push Not at hpK
      rw [hψ_out p hpK, hψ_in β hβ q hqb]; exact hpc.symm q p _ _ (hcross_out β hβ q hqb p hpK)
    · push Not at hpK hqK
      rw [hψ_out p hpK, hψ_out q hqK]; exact hwStar_all p q
  let inKR : Fin n → Prop := fun p ↦ ∃ α ∈ K, p.1 ∈ clsReps α
  let subFn : Fin n → MvPolynomial (Fin n) ℚ :=
    fun p ↦ if inKR p then X p else MvPolynomial.C (wStar p : ℚ)
  let P : MvPolynomial (Fin n) ℚ := eval₂ MvPolynomial.C subFn rem
  have hP_sum : P = ∑ γ ∈ rem.support, monomial (γ.filter inKR)
      (rem.coeff γ * (γ.filter (fun p ↦ ¬ inKR p)).prod fun p e ↦ (wStar p : ℚ) ^ e) :=
    eval₂_sub_filter_eq inKR (fun p ↦ (wStar p : ℚ)) rem
  have hP_supp : ∀ δ ∈ P.support,
      (∀ p ∈ δ.support, ∃ α ∈ K, p.1 ∈ clsReps α) ∧
      (∀ α ∈ K, monomToRaw (restrictMonom (clsReps α) δ) ∈ locB α) := fun δ hδ ↦ by
    have hnz := mem_support_iff.1 hδ; rw [hP_sum, coeff_sum] at hnz
    obtain ⟨γ, hγ, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [coeff_monomial] at hc; split_ifs at hc with he
    · refine ⟨he ▸ fun p hp ↦ ?_, fun α hα ↦ ?_⟩
      · rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hp
        by_cases h : inKR p; exacts [h, absurd (ite_eq_right h) hp]
      · have hrw : restrictMonom (clsReps α) (γ.filter inKR) =
            restrictMonom (clsReps α) γ := by
          ext i
          have happ := (restrictMonom_spec (hclsReps_eq α).2.2.1
            (fun y hy ↦ ((hclsReps_eq α).2.2.2.1 y hy).2)).2.1
          rw [happ, happ, Finsupp.filter_apply_pos _ _ ⟨α, hα, List.getElem_mem i.2⟩]
        rw [← he, hrw]; exact (hlocB_spec α).2.1 γ hγ
    · exact absurd rfl hc
  have hP_ev : ∀ u : ∀ α : Fin t, Fin (clsReps α).length → ℚ, (∀ α ∈ K, u α ∈ locR α) →
      ∀ w : Fin C.numVars → ℚ, (∀ α (_ : α ∈ K) i, w (clsEmb α i) = u α i) →
      eval w P = 0 := by
    intro u hu w hw
    let fam : Fin t → Fin C.numVars → D := fun α ↦ if h : α ∈ K then (hu α h).choose else wStar
    obtain ⟨ψ, hψ, hψ_in, hψ_out⟩ := hpatch fam fun α hα ↦ by
      rw [show fam α = (hu α hα).choose from dite_eq_left hα]; exact (hu α hα).choose_spec.1
    have hrem_zero : eval (fun p ↦ (ψ p : ℚ)) rem = 0 :=
      Instance.mem_combinatorialIdeal_iff.1 hrem_mem ψ hψ
    refine (eval_eval₂_C_eq_of_support w subFn (fun p ↦ (ψ p : ℚ)) rem
      fun γ hγ p hp ↦ ?_).trans hrem_zero
    obtain ⟨δ, hpδ⟩ := hvar_rep γ hγ p hp
    by_cases hδK : δ ∈ K
    · have hin : inKR p := ⟨δ, hδK, hpδ⟩
      rw [show subFn p = X p from ite_eq_left hin, eval_X]
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpδ
      have hpe : p = clsEmb δ ⟨i, hi⟩ := Fin.ext he.symm
      rw [hpe, hw δ hδK ⟨i, hi⟩, (hu δ hδK).choose_spec.2 ⟨i, hi⟩,
        hψ_in δ hδK (clsEmb δ ⟨i, hi⟩) ((hclsReps_eq δ).2.2.2.1 _ (List.getElem_mem hi)).1,
        show fam δ = (hu δ hδK).choose from dite_eq_left hδK]
    · have hnin : ¬ inKR p := fun ⟨α, hα, hpα⟩ ↦
        (hcls_sep α δ (fun h ↦ hδK (h ▸ hα)) p.1
          ((hclsReps_eq α).2.2.2.1 p.1 hpα).1 p.1
          ((hclsReps_eq δ).2.2.2.1 p.1 hpδ).1).1 rfl
      rw [show subFn p = MvPolynomial.C (wStar p : ℚ) from ite_eq_right hnin, eval_C,
        hψ_out p fun α hα hpα ↦ (hcls_sep α δ (fun h ↦ hδK (h ▸ hα)) p.1 hpα p.1
          ((hclsReps_eq δ).2.2.2.1 p.1 hpδ).1).1 rfl]
  have hP0 : P = 0 := eq_zero_of_eval_product_zero clsReps
    (fun α ↦ (hclsReps_eq α).2.2.1)
    (fun α y hy ↦ ((hclsReps_eq α).2.2.2.1 y hy).2)
    (fun α β hne y hy hy' ↦ (hcls_sep α β hne y ((hclsReps_eq α).2.2.2.1 y hy).1
      y ((hclsReps_eq β).2.2.2.1 y hy').1).1 rfl)
    locR hlocR_ne locB (fun α ↦ (hlocB_spec α).2.2) K P hP_supp hP_ev
  have hc0 : P.coeff γ₀ = 0 := by rw [hP0]; simp
  have hγ₀_in : ∀ p ∈ γ₀.support, inKR p := fun p hp ↦ by
    obtain ⟨α, hpα⟩ := hvar_rep γ₀ hγ₀ p hp
    exact ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, hpα⟩, hpα⟩
  have hγ₀_flt : γ₀.filter inKR = γ₀ := by
    ext p; by_cases hp : inKR p
    · rw [Finsupp.filter_apply_pos _ _ hp]
    · rw [Finsupp.filter_apply_neg _ _ hp]
      exact (Finsupp.notMem_support_iff.1 fun hm ↦ hp (hγ₀_in p hm)).symm
  have hγ₀_out : γ₀.filter (fun p ↦ ¬ inKR p) = 0 := by
    ext p; by_cases hp : inKR p
    · simp [Finsupp.filter_apply_neg, hp]
    · rw [Finsupp.filter_apply_pos (fun q ↦ ¬ inKR q) γ₀ hp]
      exact Finsupp.notMem_support_iff.1 fun hm ↦ hp (hγ₀_in p hm)
  rw [hP_sum, coeff_sum] at hc0
  simp only [coeff_monomial] at hc0
  rw [Finset.sum_eq_single γ₀] at hc0
  · simp only [hγ₀_flt, ↓reduceIte, hγ₀_out, Finsupp.prod_zero_index, mul_one] at hc0
    exact mem_support_iff.1 hγ₀ hc0
  · intro γ hγ hne
    rw [ite_eq_right]; intro hfeq; have hsub_K : K ⊆ active γ := fun α hα ↦ by
      obtain ⟨p, hp₀, hpα⟩ := (Finset.mem_filter.1 hα).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, p, ?_, hpα⟩
      have h1 : (γ.filter inKR) p ≠ 0 := by rw [hfeq]; exact Finsupp.mem_support_iff.1 hp₀
      rw [Finsupp.filter_apply_pos _ _ ⟨α, hα, hpα⟩] at h1; exact Finsupp.mem_support_iff.2 h1
    have hK_eq : active γ = K := (Finset.eq_of_subset_of_card_le hsub_K (hmax_K γ hγ)).symm
    have hγ_flt : γ.filter inKR = γ := by
      ext p; by_cases hp : inKR p
      · rw [Finsupp.filter_apply_pos _ _ hp]
      · rw [Finsupp.filter_apply_neg _ _ hp]
        refine (Finsupp.notMem_support_iff.1 fun hm ↦ hp ?_).symm
        obtain ⟨α, hpα⟩ := hvar_rep γ hγ p hm
        have hαK : α ∈ K := hK_eq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hm, hpα⟩
        exact ⟨α, hαK, hpα⟩
    exact hne (hγ_flt.symm.trans hfeq)
  · intro hnot; exact absurd hγ₀ hnot
/-- **Soundness, `degLex` Gröbner basis property, and `|D|!` degree bound for Algorithm 3
(`dualDiscGB`)**:
For every finite domain `D : Finset ℚ`, dual-discriminator-closed language `Γ : Language D`, and
instance `C : Instance Γ`, `dualDiscGB Γ C` is a finite monic `degLex` Gröbner basis of
`C.combinatorialIdeal`, and every `g ∈ dualDiscGB Γ C` has `g.totalDegree ≤ D.card.factorial`. -/
theorem dualDiscGB_isGroebnerBasis {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (C : Instance Γ) :
    _root_.MonomialOrder.degLex.IsGroebnerBasis (dualDiscGB Γ C : Set _) C.combinatorialIdeal ∧
    (∀ g ∈ dualDiscGB Γ C, g ≠ 0 ∧ _root_.MonomialOrder.degLex.Monic g ∧
      g.totalDegree ≤ D.card.factorial) := by
  classical
  set n := C.numVars; set m := D.card; set dl := domList D
  set tbl := langProjTable Γ; set ri := instanceToRaw Γ C
  have hri1 : ri.1 = n := rfl
  have hunsat_case : C.solutions = ∅ → dualDiscRawGB D tbl ri = [[([], (1 : ℚ))]] →
      _root_.MonomialOrder.degLex.IsGroebnerBasis (dualDiscGB Γ C : Set _) C.combinatorialIdeal ∧
      (∀ g ∈ dualDiscGB Γ C, g ≠ 0 ∧ _root_.MonomialOrder.degLex.Monic g ∧
        g.totalDegree ≤ m.factorial) := fun hempty hraw_eq ↦ by
    have hG_eq : dualDiscGB Γ C = {1} := by
      simp [dualDiscGB_eq_toFinset, ri, tbl, hraw_eq, rawToMvPoly_const_one]
    have h1_mem : (1 : MvPolynomial (Fin n) ℚ) ∈ C.combinatorialIdeal :=
      Instance.mem_combinatorialIdeal_iff.2 fun φ hφ ↦ absurd hφ (by simp [hempty])
    rw [hG_eq]
    refine ⟨(_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun _ _ hg0 ↦ isUnit_iff_ne_zero.2 (_root_.MonomialOrder.leadingCoeff_ne_zero_iff.2 hg0))).2
        ⟨by simpa using h1_mem, fun p _ _ ↦ ⟨1, by simp, one_ne_zero, by simp⟩⟩, fun g hg ↦ ?_⟩
    rw [Finset.mem_singleton.1 hg]
    exact ⟨one_ne_zero, _root_.MonomialOrder.degLex.monic_one, by simp⟩
  by_cases hemp0 : rawHasEmptyRel tbl ri = true
  · exact hunsat_case (solutions_eq_empty_of_rawHasEmptyRel hemp0)
      (by simp [dualDiscRawGB_eq_ite, hemp0])
  have hno_emp : rawHasEmptyRel tbl ri = false := Bool.eq_false_iff.2 hemp0
  by_cases hn0 : n = 0
  · have hraw_eq : dualDiscRawGB D tbl ri = [] := by simp [dualDiscRawGB_eq_ite, hno_emp, hri1, hn0]
    have hG_eq : dualDiscGB Γ C = ∅ := by simp [dualDiscGB_eq_toFinset, ri, tbl, hraw_eq]
    have hsol0 : (fun i : Fin n ↦ absurd i.2 (by omega)) ∈ C.solutions := by
      rw [Instance.mem_solutions_iff]; intro c hc; obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2
        fun he ↦ hemp0 ((rawHasEmptyRel_iff C).2 ⟨c, hc, he⟩)
      change (fun i ↦ (fun k : Fin n ↦ absurd k.2 (by omega)) (c.scope i)) ∈ c.rel.tuples
      rwa [show (fun i ↦ (fun k : Fin n ↦ absurd k.2 (by omega)) (c.scope i)) = t from
        funext fun j ↦ absurd (c.scope j).2 (by omega)]
    have hbot : C.combinatorialIdeal = ⊥ := by
      ext f; rw [Instance.mem_combinatorialIdeal_iff, Ideal.mem_bot]
      refine ⟨fun hf ↦ ?_, fun hf φ _ ↦ by rw [hf, map_zero]⟩
      have hconst : f = MvPolynomial.C (f.coeff 0) := by
        ext γ; rw [show γ = 0 from Finsupp.ext fun i ↦ absurd i.2 (by omega)]; simp
      have h0 := hf _ hsol0; rw [hconst, eval_C] at h0; rw [hconst, h0, map_zero]
    rw [hG_eq, hbot]
    exact ⟨(_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree (by simp)).2
      ⟨by simp, fun p hp hp0 ↦ absurd (Ideal.mem_bot.1 hp) hp0⟩, by simp⟩
  by_cases hm0 : m = 0
  · have hemp : C.solutions = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun φ _ ↦
      Nat.ne_of_gt (Finset.card_pos.2 ⟨_, (φ ⟨0, Nat.pos_of_ne_zero hn0⟩).2⟩) hm0
    exact hunsat_case hemp (by simp [dualDiscRawGB_eq_ite, hno_emp, hri1, hn0, m, hm0])
  have hcpc_of : ∀ (net : RawNet), stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C) = net →
      netHasEmptyDom n m net = false → ∀ xi ∈ cpcRawClasses n m net,
      let sr := cpcColumnSplit n m net xi; let Y := sr.2
      let idxPts := cpcIdxPts n m net xi Y
      let fb := fglmRun Y.length (idxPts.map fun row ↦ row.map fun a ↦ dl.getD a 0)
      let Xi := (xi.filterMap fun p ↦ if h : p < n then some ⟨p, h⟩ else none).toFinset
      Y ≠ [] ∧ Y.Pairwise (· < ·) ∧ (∀ y ∈ Y, y ∈ xi ∧ y < n) ∧ Y.length ≤ m.factorial ∧
      (∀ p ∈ xi, p < n) ∧ (∀ p ∈ xi, p ∈ Y ∨ ∃ r' ∈ Y, (p, r') ∈ sr.1 ∧ p < r' ∧
        ∀ (hp : p < n) (hr : r' < n), ∀ φ ∈ C.solutions, φ ⟨p, hp⟩ = φ ⟨r', hr⟩) ∧
      cpcFGLMLookup D (Y.length, idxPts) = fb.1 ∧
      (∀ g ∈ cpcClassRawGB D n net xi, RawPoly.WF n g ∧
        (∃ q tl, g = (q, 1) :: tl ∧ 1 ≤ q.length ∧ q.length ≤ m) ∧
        rawToMvPoly n g ∈ cpcClassIdeal C Xi ∧ rawToMvPoly n g ∈ C.combinatorialIdeal ∧
        (rawToMvPoly n g).vars ⊆ Xi ∧ (rawToMvPoly n g).totalDegree ≤ m) ∧ [] ∈ fb.2 ∧
      (∀ γ : Fin n →₀ ℕ, (∀ g ∈ fb.1, ¬rawToMonom n (embedRawMonom Y (g.headD ([], 0)).1) ≤ γ) →
        monomToRaw (restrictMonom Y γ) ∈ fb.2) ∧
      (∀ P : MvPolynomial (Fin Y.length) ℚ, (∀ α ∈ P.support, monomToRaw α ∈ fb.2) →
        (∀ φ ∈ C.solutions, eval (fun i ↦ if h : Y[i.1] < n then (φ ⟨Y[i.1], h⟩ : ℚ) else 0) P = 0)
          → P = 0) ∧ _root_.MonomialOrder.degLex.IsGroebnerBasis
        (((cpcClassRawGB D n net xi).map (rawToMvPoly n)).toFinset : Set _) (cpcClassIdeal C Xi) :=
    by rintro _ rfl hne xi hxi; exact cpcClassRawGB_spec hΓ C hne hxi
  have hpc_ex := stabilizePC_exact hΓ C (Or.inr hno_emp)
  rw [show pcNet D C = stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C) from rfl] at hpc_ex
  generalize hnet_def : stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C) = net at hpc_ex
  obtain ⟨_, hemp_pc, hnemp_pc⟩ := hpc_ex
  cases hne_b : netHasEmptyDom n m net with
  | true =>
    exact hunsat_case (hemp_pc hne_b)
      (by simp [dualDiscRawGB_eq_ite, hno_emp, hri1, hn0, m, tbl, ri, hm0, hnet_def, hne_b])
  | false =>
    have hcpc_sp := hcpc_of net hnet_def hne_b; clear hcpc_of
    obtain ⟨hsol_ne, hpc, hdom_eq, hrel_eq, hsol⟩ := hnemp_pc hne_b
    have hdom_ne : ∀ p : Fin n, (netDom n net p).Nonempty := fun p ↦ (hdom_eq p).1
    have hmaj : IsMajorityOp (dualDiscriminator : (Fin 3 → D) → D) :=
      isDualDiscriminatorOp_dualDiscriminator.isMajorityOp
    have hdd : IsDualDiscriminatorOp (dualDiscriminator : (Fin 3 → D) → D) :=
      isDualDiscriminatorOp_dualDiscriminator
    set singG : List RawPoly :=
      (singletonRawVars n m net).map fun pa ↦ rawDomainPoly pa.1 [dl.getD pa.2 0]
    set s2Cls := size2RawClasses n m net; set s2G := s2Cls.flatMap (size2ClassRawGB dl n m net)
    set s2Reps := s2Cls.map fun e ↦ [e.getLastD 0]; set cpcCls := cpcRawClasses n m net
    set cpcG := cpcCls.flatMap (cpcClassRawGB D n net)
    set cpcReps := cpcCls.map fun xi ↦ (cpcColumnSplit n m net xi).2
    set allReps := s2Reps ++ cpcReps
    set fanG : List RawPoly := (List.range allReps.length).flatMap fun i ↦
      ((List.range allReps.length).filter fun j ↦ decide (i < j)).flatMap fun j ↦
        crossTwoFanRawGB dl n m net (allReps.getD i []) (allReps.getD j [])
    set rawAll := singG ++ s2G ++ cpcG ++ fanG
    have hraw_eq : dualDiscRawGB D tbl ri = canonRawBasis rawAll := by
      simp [dualDiscRawGB_eq_ite, hno_emp, hri1, hn0, m, tbl, ri, hm0, hnet_def, hne_b, singG,
        s2Cls, s2G, s2Reps, cpcCls, cpcG, cpcReps, allReps, fanG, rawAll, dl]
    clear hnet_def
    obtain ⟨hs2_wf, hs2_cov, hs2_disj, hs2_iff⟩ := buildPermClasses_spec 2 2 hpc hdom_ne
    obtain ⟨hcpc_wf, hcpc_cov, hcpc_disj, hcpc_iff⟩ := buildPermClasses_spec 3 0 hpc hdom_ne
    have hs2_one : ∀ e ∈ s2Cls, let r := e.getLastD 0
        r ∈ e ∧ r < n ∧ (∀ p ∈ e, p < n ∧ (p ≠ r → p < r)) ∧
        (∀ hrn : r < n, ∃ b₁ b₂ : D, b₁ ≠ b₂ ∧ netDom n net ⟨r, hrn⟩ = {b₁, b₂} ∧
          rawDomainPoly r [dl.getD ((netDomIndices n m net r).getD 0 0) 0,
            dl.getD ((netDomIndices n m net r).getD 1 0) 0] ∈ size2ClassRawGB dl n m net e ∧
          rawToMvPoly n (rawDomainPoly r [dl.getD ((netDomIndices n m net r).getD 0 0) 0,
            dl.getD ((netDomIndices n m net r).getD 1 0) 0]) =
              domainPoly {(b₁ : ℚ), (b₂ : ℚ)} ⟨r, hrn⟩) ∧
        (∀ g ∈ size2ClassRawGB dl n m net e, RawPoly.WF n g ∧ (∃ q tl, g = (q, 1) :: tl) ∧
          rawToMvPoly n g ∈ C.combinatorialIdeal ∧ rawToMvPoly n g ∈ setD D n ∪ setL D n ∧
          (rawToMvPoly n g).totalDegree ≤ m.factorial) ∧
        (∀ j ∈ e, j ≠ r → ∃ g ∈ size2ClassRawGB dl n m net e, ∃ tl, g = ([j], 1) :: tl) := by
      intro e he; obtain ⟨hene, hes, hein⟩ := hs2_wf e he; set r := e.getLastD 0
      have hr_eq : r = e.getLast hene := getLastD_eq_getLast_of_ne_nil hene
      have hr_e : r ∈ e := hr_eq ▸ List.getLast_mem hene; have hr_n : r < n := (hein r hr_e).1
      have hp_lt_r : ∀ p ∈ e, p < n ∧ (p ≠ r → p < r) := fun p hp ↦ by
        refine ⟨(hein p hp).1, fun hne ↦ ?_⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hle_last : r = e[e.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hene) (by omega)) :=
          hr_eq.trans (List.getLast_eq_getElem hene)
        rw [hle_last] at hne ⊢; exact List.pairwise_iff_getElem.1 hes i (e.length - 1) hi _
          (lt_of_le_of_ne (Nat.le_sub_one_of_lt hi) fun h ↦ hne (by simp [h]))
      have hsr_len : (netDomIndices n m net r).length = 2 := by
        have h := (hein r hr_e).2; exact le_antisymm (h.2.resolve_left (by decide)) h.1
      have hsr_nd : (netDomIndices n m net r).Nodup := List.nodup_range.filter _
      obtain ⟨b₁i, b₂i, hsr_eq⟩ : ∃ b₁i b₂i, netDomIndices n m net r = [b₁i, b₂i] := by
        cases hl : netDomIndices n m net r with
        | nil => simp [hl] at hsr_len
        | cons x xs =>
          cases xs with
          | nil => simp [hl] at hsr_len
          | cons y ys =>
            cases ys with
            | nil => exact ⟨x, y, rfl⟩
            | cons _ _ => simp [hl] at hsr_len
      have hb_ne_i : b₁i ≠ b₂i := by rw [hsr_eq] at hsr_nd; simpa using hsr_nd
      obtain ⟨hb1m, hb1d⟩ := (mem_netDomIndices_iff (D := D) ⟨r, hr_n⟩ b₁i).1 (by rw [hsr_eq]; simp)
      obtain ⟨hb2m, hb2d⟩ := (mem_netDomIndices_iff (D := D) ⟨r, hr_n⟩ b₂i).1 (by rw [hsr_eq]; simp)
      let b₁ : D := idxToDom ⟨b₁i, hb1m⟩
      let b₂ : D := idxToDom ⟨b₂i, hb2m⟩
      have hb_ne : b₁ ≠ b₂ := fun h ↦ hb_ne_i (by
        have := congrArg (fun d ↦ (domToIdx d).1) h
        simpa [b₁, b₂, domToIdx_idxToDom] using this)
      have hb_qne : (b₁ : ℚ) ≠ (b₂ : ℚ) := fun h ↦ hb_ne (Subtype.ext h)
      have hdom_r : netDom n net ⟨r, hr_n⟩ = {b₁, b₂} := by
        ext x; constructor
        · intro hx
          have hm := (mem_netDomIndices_iff ⟨r, hr_n⟩ (domToIdx x).1).2
            ⟨(domToIdx x).2, by rwa [idxToDom_domToIdx]⟩
          rw [hsr_eq] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h1 | h2
          · exact Or.inl ((domEquivFin D).injective (by
              change domToIdx x = domToIdx b₁
              rw [show domToIdx b₁ = ⟨b₁i, hb1m⟩ from domToIdx_idxToDom _]; exact Fin.ext h1))
          · exact Or.inr ((domEquivFin D).injective (by
              change domToIdx x = domToIdx b₂
              rw [show domToIdx b₂ = ⟨b₂i, hb2m⟩ from domToIdx_idxToDom _]; exact Fin.ext h2))
        · rintro (rfl | rfl); exacts [hb1d, hb2d]
      have hm_ge2 : 2 ≤ m := by
        have hsub : ({(b₁ : ℚ), (b₂ : ℚ)} : Finset ℚ) ⊆ D := fun x hx ↦ by
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact b₁.2
          · exact Finset.mem_singleton.1 hx ▸ b₂.2
        have hc : ({(b₁ : ℚ), (b₂ : ℚ)} : Finset ℚ).card = 2 := Finset.card_pair hb_qne
        exact hc ▸ Finset.card_le_card hsub
      have h2_le_fac : 2 ≤ m.factorial := hm_ge2.trans (Nat.self_le_factorial m)
      have hdl1 : dl.getD ((netDomIndices n m net r).getD 0 0) 0 = (b₁ : ℚ) := by
        rw [hsr_eq]; exact domList_getD_eq hb1m
      have hdl2 : dl.getD ((netDomIndices n m net r).getD 1 0) 0 = (b₂ : ℚ) := by
        rw [hsr_eq]; exact domList_getD_eq hb2m
      obtain ⟨hd_wf, _, ⟨hd_tl, hd_cons⟩, hd_dp⟩ := rawDomainPoly_spec hr_n [(b₁ : ℚ), (b₂ : ℚ)]
      have hd_nd : ([(b₁ : ℚ), (b₂ : ℚ)]).Nodup := by simp [hb_qne]
      have hd_eq : rawToMvPoly n (rawDomainPoly r [(b₁ : ℚ), (b₂ : ℚ)]) =
          domainPoly {(b₁ : ℚ), (b₂ : ℚ)} ⟨r, hr_n⟩ := by
        simpa using hd_dp hd_nd
      have hd_comb : rawToMvPoly n (rawDomainPoly r [(b₁ : ℚ), (b₂ : ℚ)]) ∈
          C.combinatorialIdeal := by
        rw [Instance.mem_combinatorialIdeal_iff, hd_eq]; intro φ hφ
        change aeval (fun i ↦ (φ i : ℚ)) (domainPoly {(b₁ : ℚ), (b₂ : ℚ)} ⟨r, hr_n⟩) = 0
        rw [aeval_domainPoly_eq_zero_iff]
        have hφr : φ ⟨r, hr_n⟩ ∈ netDom n net ⟨r, hr_n⟩ := (hsol φ).1 hφ ⟨r, hr_n⟩ ⟨r, hr_n⟩
        rw [hdom_r] at hφr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφr
        rcases hφr with he | he <;> simp [he]
      have hline_spec : ∀ j ∈ e, j ≠ r →
          let a₁ := dl.getD (netPermPartner n m net r j b₁i) 0
          let a₂ := dl.getD (netPermPartner n m net r j b₂i) 0
          let gl := rawLinePoly j r a₁ (b₁ : ℚ) a₂ (b₂ : ℚ)
          RawPoly.WF n gl ∧ (∃ tl, gl = ([j], 1) :: tl) ∧
          rawToMvPoly n gl ∈ C.combinatorialIdeal ∧
          rawToMvPoly n gl ∈ setL D n ∧
          (rawToMvPoly n gl).totalDegree = 1 := by
        intro j hj hjne
        have hjr : j < r := (hp_lt_r j hj).2 hjne
        have hjn : j < n := hjr.trans hr_n
        have hperm : IsPermutationBinaryRel (netRel (D := D) n net ⟨r, hr_n⟩ ⟨j, hjn⟩) :=
          (netIsPerm_iff hpc hdom_ne ⟨r, hr_n⟩ ⟨j, hjn⟩).1
            ((hs2_iff e he r hr_e ⟨j, hjn⟩).1 hj)
        obtain ⟨ha1m, _, hr1⟩ := netPermPartner_spec hpc ⟨r, hr_n⟩ ⟨j, hjn⟩ hb1m hb1d
        obtain ⟨ha2m, _, hr2⟩ := netPermPartner_spec hpc ⟨r, hr_n⟩ ⟨j, hjn⟩ hb2m hb2d
        let d₁ : D := idxToDom ⟨_, ha1m⟩; let d₂ : D := idxToDom ⟨_, ha2m⟩
        have hd_ne : (d₁ : ℚ) ≠ (d₂ : ℚ) := fun he ↦
          hb_ne (hperm.2 b₁ b₂ d₁ hr1 (Subtype.ext he ▸ hr2))
        have ha1_eq : dl.getD (netPermPartner n m net r j b₁i) 0 = (d₁ : ℚ) :=
          domList_getD_eq ha1m
        have ha2_eq : dl.getD (netPermPartner n m net r j b₂i) 0 = (d₂ : ℚ) :=
          domList_getD_eq ha2m
        obtain ⟨hl_wf, _, ⟨tl, hl_cons, _⟩, hl_td, hl_ev, hl_setL⟩ :=
          rawLinePoly_spec hjr hr_n hd_ne hb_qne
        rw [ha1_eq, ha2_eq]
        refine ⟨hl_wf, ⟨tl, hl_cons⟩, Instance.mem_combinatorialIdeal_iff.2 fun φ hφ ↦ ?_,
          hl_setL D d₁.2 d₂.2 b₁.2 b₂.2, hl_td⟩
        have hφ_rel := (hsol φ).1 hφ ⟨r, hr_n⟩ ⟨j, hjn⟩
        have hφr : φ ⟨r, hr_n⟩ ∈ ({b₁, b₂} : Set D) := hdom_r ▸ (hsol φ).1 hφ ⟨r, hr_n⟩ ⟨r, hr_n⟩
        refine hl_ev _ ?_
        rcases hφr with h1 | h2
        · rw [Set.mem_singleton_iff.1 h1] at hφ_rel ⊢
          exact Or.inl ⟨congrArg Subtype.val (hperm.1 b₁ _ _ hφ_rel hr1), rfl⟩
        · rw [Set.mem_singleton_iff.1 h2] at hφ_rel ⊢
          exact Or.inr ⟨congrArg Subtype.val (hperm.1 b₂ _ _ hφ_rel hr2), rfl⟩
      refine ⟨hr_e, hr_n, hp_lt_r,
        fun _ ↦ ⟨b₁, b₂, hb_ne, hdom_r, by simp [size2ClassRawGB_eq_cons, r], by rwa [hdl1, hdl2]⟩,
        fun g hg ↦ ?_,
        fun j hj hjne ↦ ?_⟩
      · rw [size2ClassRawGB_eq_cons] at hg
        rcases List.mem_cons.1 hg with rfl | hgl
        · rw [hsr_eq]
          simp only [List.getD_cons_zero, List.getD_cons_succ,
            show dl.getD b₁i 0 = (b₁ : ℚ) from domList_getD_eq hb1m,
            show dl.getD b₂i 0 = (b₂ : ℚ) from domList_getD_eq hb2m]
          have htd : (rawToMvPoly n (rawDomainPoly r [(b₁ : ℚ), (b₂ : ℚ)])).totalDegree = 2 := by
            rw [hd_eq, totalDegree_domainPoly, Finset.card_pair hb_qne]
          exact ⟨hd_wf, ⟨[r, r], hd_tl, hd_cons⟩, hd_comb,
            Or.inl ⟨⟨r, hr_n⟩, {(b₁ : ℚ), (b₂ : ℚ)}, fun x hx ↦
              (Finset.mem_insert.1 hx).elim (· ▸ b₁.2) (fun h ↦ Finset.mem_singleton.1 h ▸ b₂.2),
              hd_eq⟩, htd.le.trans h2_le_fac⟩
        · obtain ⟨j, hjf, rfl⟩ := List.mem_map.1 hgl
          obtain ⟨hje, hjne⟩ := List.mem_filter.1 hjf
          obtain ⟨hsp1, ⟨tl_l, hsp2⟩, hsp3, hsp4, hsp5⟩ :=
            hline_spec j hje (of_decide_eq_true hjne)
          have hgeq : rawLinePoly j r (dl.getD (netPermPartner n m net r j
                ((netDomIndices n m net r).getD 0 0)) 0)
              (dl.getD ((netDomIndices n m net r).getD 0 0) 0)
              (dl.getD (netPermPartner n m net r j
                ((netDomIndices n m net r).getD 1 0)) 0)
              (dl.getD ((netDomIndices n m net r).getD 1 0) 0) =
            rawLinePoly j r (dl.getD (netPermPartner n m net r j b₁i) 0) (b₁ : ℚ)
              (dl.getD (netPermPartner n m net r j b₂i) 0) (b₂ : ℚ) := by
            have hg0 : (netDomIndices n m net r).getD 0 0 = b₁i := by rw [hsr_eq]; rfl
            have hg1 : (netDomIndices n m net r).getD 1 0 = b₂i := by rw [hsr_eq]; rfl
            rw [hg0, hg1, domList_getD_eq hb1m, domList_getD_eq hb2m]
          rw [hgeq]; exact ⟨hsp1, ⟨[j], tl_l, hsp2⟩, hsp3, Or.inr hsp4,
            hsp5.le.trans ((by omega : 1 ≤ 2).trans h2_le_fac)⟩
      · have hsp := hline_spec j hj hjne
        obtain ⟨tl, hcons⟩ := hsp.2.1
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.2
          ⟨j, List.mem_filter.2 ⟨hj, decide_eq_true hjne⟩, rfl⟩), tl, ?_⟩
        have hg0 : (netDomIndices n m net r).getD 0 0 = b₁i := by rw [hsr_eq]; rfl
        have hg1 : (netDomIndices n m net r).getD 1 0 = b₂i := by rw [hsr_eq]; rfl
        rw [hg0, hg1, show dl.getD b₁i 0 = (b₁ : ℚ) from domList_getD_eq hb1m,
          show dl.getD b₂i 0 = (b₂ : ℚ) from domList_getD_eq hb2m]
        exact hcons
    have hsing_one : ∀ pa ∈ singletonRawVars n m net,
        pa.1 < n ∧ pa.2 < m ∧
        (∀ (h1 : pa.1 < n) (h2 : pa.2 < m), netDom n net ⟨pa.1, h1⟩ = {idxToDom ⟨pa.2, h2⟩}) ∧
        let g := rawDomainPoly pa.1 [dl.getD pa.2 0]
        RawPoly.WF n g ∧ (∃ tl, g = ([pa.1], 1) :: tl) ∧
        rawToMvPoly n g ∈ C.combinatorialIdeal ∧
        rawToMvPoly n g ∈ setD D n ∧
        (rawToMvPoly n g).totalDegree = 1 := by
      intro pa hpa
      simp only [singletonRawVars_eq_map_filter, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hpa
      obtain ⟨p, ⟨hpn, hlen1⟩, rfl⟩ := hpa
      obtain ⟨ai, hsp_eq⟩ : ∃ ai, netDomIndices n m net p = [ai] := by
        cases hl : netDomIndices n m net p with
        | nil => simp [hl] at hlen1
        | cons a as => cases as with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp [hl] at hlen1
      simp only [hsp_eq, List.headD_cons]
      obtain ⟨ham, had⟩ := (mem_netDomIndices_iff (D := D) ⟨p, hpn⟩ ai).1 (by rw [hsp_eq]; simp)
      let a : D := idxToDom ⟨ai, ham⟩
      have hdom_p : netDom n net ⟨p, hpn⟩ = {a} := by
        ext x; refine ⟨fun hx ↦ ?_, fun h ↦ (Set.mem_singleton_iff.1 h) ▸ had⟩
        have hm := (mem_netDomIndices_iff ⟨p, hpn⟩ (domToIdx x).1).2
          ⟨(domToIdx x).2, by rwa [idxToDom_domToIdx]⟩
        rw [hsp_eq] at hm; rw [List.mem_singleton] at hm
        exact Set.mem_singleton_iff.2 ((domEquivFin D).injective (by
          change domToIdx x = domToIdx a
          rw [show domToIdx a = ⟨ai, ham⟩ from domToIdx_idxToDom _]; exact Fin.ext hm))
      have hdla : dl.getD ai 0 = (a : ℚ) := domList_getD_eq ham
      obtain ⟨hwf, _, ⟨tl, hcons⟩, hdp⟩ := rawDomainPoly_spec hpn [(a : ℚ)]
      have hdp_eq : rawToMvPoly n (rawDomainPoly p [(a : ℚ)]) = domainPoly {(a : ℚ)} ⟨p, hpn⟩ := by
        simpa using hdp (List.nodup_singleton _)
      rw [hdla]
      refine ⟨hpn, ham, fun _ _ ↦ hdom_p, hwf, ⟨tl, hcons⟩,
        Instance.mem_combinatorialIdeal_iff.2 fun φ hφ ↦ ?_,
        ⟨⟨p, hpn⟩, {(a : ℚ)}, by simp [a.2], hdp_eq⟩,
        by rw [hdp_eq, totalDegree_domainPoly, Finset.card_singleton]⟩
      rw [hdp_eq]
      change aeval (fun i ↦ (φ i : ℚ)) (domainPoly {(a : ℚ)} ⟨p, hpn⟩) = 0
      rw [aeval_domainPoly_eq_zero_iff]; have hφp : φ ⟨p, hpn⟩ = a :=
        Set.mem_singleton_iff.1 (hdom_p ▸ (hsol φ).1 hφ ⟨p, hpn⟩ ⟨p, hpn⟩)
      simp [hφp]
    set t := allReps.length
    have hallCls_eq : t = s2Cls.length + cpcCls.length := by simp [t, allReps, s2Reps, cpcReps]
    let clsVars : Fin t → List ℕ := fun α ↦
      if h : α.1 < s2Cls.length then s2Cls[α.1]
      else cpcCls[α.1 - s2Cls.length]'(by omega)
    let clsReps : Fin t → List ℕ := fun α ↦ allReps[α.1]
    have hclsReps_eq : ∀ α : Fin t,
        allReps.getD α.1 [] = clsReps α ∧
        clsReps α ≠ [] ∧ (clsReps α).Pairwise (· < ·) ∧
        (∀ y ∈ clsReps α, y ∈ clsVars α ∧ y < n) ∧
        (∀ p ∈ clsVars α, p < n ∧ 2 ≤ (netDomIndices n m net p).length) ∧
        (∀ (p : ℕ) (_ : p ∈ clsVars α) (q : ℕ) (_ : q ∈ clsVars α) (hp : p < n) (hq : q < n),
          IsPermutationBinaryRel (netRel (D := D) n net ⟨p, hp⟩ ⟨q, hq⟩)) := by
      intro α
      have hgd : allReps.getD α.1 [] = allReps[α.1] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem α.2]
      by_cases h : α.1 < s2Cls.length
      · have hs2len : α.1 < s2Reps.length := by simpa [s2Reps] using h
        have hcr : clsReps α = [s2Cls[α.1].getLastD 0] := by
          change (s2Reps ++ cpcReps)[α.1] = _
          rw [List.getElem_append_left hs2len]; simp [s2Reps]
        have hcv : clsVars α = s2Cls[α.1] := dite_eq_left h
        have he_mem : s2Cls[α.1] ∈ s2Cls := List.getElem_mem h
        obtain ⟨hr_e, hr_n, _, _, _, _⟩ := hs2_one _ he_mem
        have hein := (hs2_wf _ he_mem).2.2
        refine ⟨hgd, by simp [hcr], by simp [hcr],
          fun y hy ↦ by rw [hcr, List.mem_singleton] at hy; subst hy; exact ⟨hcv ▸ hr_e, hr_n⟩,
          fun p hp ↦ by rw [hcv] at hp; exact ⟨(hein p hp).1, (hein p hp).2.1⟩,
          fun p hp q hq hpn hqn ↦ ?_⟩
        rw [hcv] at hp hq; exact (netIsPerm_iff hpc hdom_ne ⟨p, hpn⟩ ⟨q, hqn⟩).1
          ((hs2_iff _ he_mem p hp ⟨q, hqn⟩).1 hq)
      · have hs2le : s2Reps.length ≤ α.1 := by rw [List.length_map]; omega
        have hk : α.1 - s2Cls.length < cpcCls.length := by omega
        have hcr : clsReps α = (cpcColumnSplit n m net cpcCls[α.1 - s2Cls.length]).2 := by
          change (s2Reps ++ cpcReps)[α.1] = _
          rw [List.getElem_append_right hs2le]
          simp [s2Reps, cpcReps]
        have hcv : clsVars α = cpcCls[α.1 - s2Cls.length] := dite_eq_right h
        have hxi_mem : cpcCls[α.1 - s2Cls.length] ∈ cpcCls := List.getElem_mem hk
        have hsp := hcpc_sp _ hxi_mem
        have hein := (hcpc_wf _ hxi_mem).2.2
        refine ⟨hgd, hcr ▸ hsp.1, hcr ▸ hsp.2.1,
          fun y hy ↦ by rw [hcv]; exact hsp.2.2.1 y (hcr ▸ hy),
          fun p hp ↦ by
            rw [hcv] at hp; have h3 : 3 ≤ (netDomIndices n m net p).length := (hein p hp).2.1
            exact ⟨(hein p hp).1, by omega⟩,
          fun p hp q hq hpn hqn ↦ ?_⟩
        rw [hcv] at hp hq; exact (netIsPerm_iff hpc hdom_ne ⟨p, hpn⟩ ⟨q, hqn⟩).1
          ((hcpc_iff _ hxi_mem p hp ⟨q, hqn⟩).1 hq)
    have hcls_sep : ∀ α β : Fin t, α ≠ β →
        ∀ (p : ℕ) (hp : p ∈ clsVars α) (q : ℕ) (hq : q ∈ clsVars β),
          p ≠ q ∧ ¬ IsPermutationBinaryRel (netRel (D := D) n net
            ⟨p, ((hclsReps_eq α).2.2.2.2.1 p hp).1⟩
            ⟨q, ((hclsReps_eq β).2.2.2.2.1 q hq).1⟩) := by
      intro α β hne p hp q hq
      have hpn : p < n := ((hclsReps_eq α).2.2.2.2.1 p hp).1
      have hqn : q < n := ((hclsReps_eq β).2.2.2.2.1 q hq).1
      have hnot_perm : ¬ IsPermutationBinaryRel (netRel (D := D) n net
          ⟨p, hpn⟩ ⟨q, hqn⟩) := by
        intro hperm
        have hsz_eq : (netDomIndices n m net p).length = (netDomIndices n m net q).length :=
          ((isPermutationRel_equiv_of_pc hpc).2.1 ⟨p, hpn⟩ ⟨q, hqn⟩ hperm).2
        by_cases hα : α.1 < s2Cls.length <;> by_cases hβ : β.1 < s2Cls.length
        · have hp' : p ∈ s2Cls[α.1] := by simpa only [clsVars, dite_eq_left hα] using hp
          have hq' : q ∈ s2Cls[β.1] := by simpa only [clsVars, dite_eq_left hβ] using hq
          have hq_in_α : q ∈ s2Cls[α.1] := (hs2_iff _ (List.getElem_mem hα) p hp'
            ⟨q, hqn⟩).2 ((netIsPerm_iff hpc hdom_ne ⟨p, hpn⟩ ⟨q, hqn⟩).2 hperm)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact List.pairwise_iff_getElem.1 hs2_disj α.1 β.1 hα hβ hlt q hq_in_α hq'
          · exact List.pairwise_iff_getElem.1 hs2_disj β.1 α.1 hβ hα hgt q hq' hq_in_α
        · have hβk : β.1 - s2Cls.length < cpcCls.length := by omega
          have hp' : p ∈ s2Cls[α.1] := by simpa only [clsVars, dite_eq_left hα] using hp
          have hq' : q ∈ cpcCls[β.1 - s2Cls.length] := by
            simpa only [clsVars, dite_eq_right hβ] using hq
          have h1 : (netDomIndices n m net p).length ≤ 2 :=
            ((hs2_wf _ (List.getElem_mem hα)).2.2 p hp').2.2.resolve_left (by decide)
          have h2 : 3 ≤ (netDomIndices n m net q).length :=
            ((hcpc_wf _ (List.getElem_mem hβk)).2.2 q hq').2.1
          omega
        · have hαk : α.1 - s2Cls.length < cpcCls.length := by omega
          have hp' : p ∈ cpcCls[α.1 - s2Cls.length] := by
            simpa only [clsVars, dite_eq_right hα] using hp
          have hq' : q ∈ s2Cls[β.1] := by simpa only [clsVars, dite_eq_left hβ] using hq
          have h1 : 3 ≤ (netDomIndices n m net p).length :=
            ((hcpc_wf _ (List.getElem_mem hαk)).2.2 p hp').2.1
          have h2 : (netDomIndices n m net q).length ≤ 2 :=
            ((hs2_wf _ (List.getElem_mem hβ)).2.2 q hq').2.2.resolve_left (by decide)
          omega
        · set i := α.1 - s2Cls.length; set j := β.1 - s2Cls.length
          have hi : i < cpcCls.length := by omega
          have hj : j < cpcCls.length := by omega
          have hp' : p ∈ cpcCls[i] := by simpa only [clsVars, dite_eq_right hα] using hp
          have hq' : q ∈ cpcCls[j] := by simpa only [clsVars, dite_eq_right hβ] using hq
          have hq_in_i : q ∈ cpcCls[i] := (hcpc_iff _ (List.getElem_mem hi) p hp'
            ⟨q, hqn⟩).2 ((netIsPerm_iff hpc hdom_ne ⟨p, hpn⟩ ⟨q, hqn⟩).2 hperm)
          have hij : i ≠ j := by have := Fin.val_ne_of_ne hne; omega
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact List.pairwise_iff_getElem.1 hcpc_disj i j hi hj hlt q hq_in_i hq'
          · exact List.pairwise_iff_getElem.1 hcpc_disj j i hj hi hgt q hq' hq_in_i
      refine ⟨fun heq ↦ hnot_perm ?_, hnot_perm⟩
      have hfeq : (⟨p, hpn⟩ : Fin n) = ⟨q, hqn⟩ := Fin.ext heq
      rw [← hfeq]; exact (isPermutationRel_equiv_of_pc hpc).1 ⟨p, hpn⟩
    have hcross_dich : ∀ (α β : Fin t), α ≠ β →
        ∀ (p : ℕ) (hp : p ∈ clsVars α) (q : ℕ) (hq : q ∈ clsVars β),
          let fp : Fin n := ⟨p, ((hclsReps_eq α).2.2.2.2.1 p hp).1⟩
          let fq : Fin n := ⟨q, ((hclsReps_eq β).2.2.2.2.1 q hq).1⟩
          IsCompleteBinaryRel (netRel (D := D) n net fp fq) ∨
          IsTwoFanBinaryRel (netRel (D := D) n net fp fq) := by
      intro α β hne p hp q hq fp fq
      rcases (hdd.isBinaryPolymorphism_iff).1 (hrel_eq fp fq).1 with hperm | hcomp | hfan
      · exact absurd hperm (hcls_sep α β hne p hp q hq).2
      · exact Or.inl hcomp
      · exact Or.inr hfan
    have hfan_all : ∀ g ∈ fanG, RawPoly.WF n g ∧ (∃ q tl, g = (q, 1) :: tl) ∧
        rawToMvPoly n g ∈ C.combinatorialIdeal ∧
        rawToMvPoly n g ∈ setF D n ∧
        (rawToMvPoly n g).totalDegree ≤ m.factorial := by
      intro g hg
      simp only [fanG, List.mem_flatMap, List.mem_range, List.mem_filter,
        decide_eq_true_eq] at hg
      obtain ⟨i, hi, j, ⟨hj, hij⟩, hgf⟩ := hg
      let α : Fin t := ⟨i, hi⟩; let β : Fin t := ⟨j, hj⟩
      have hαβ : α ≠ β := fun h ↦ ne_of_lt hij (congrArg Fin.val h)
      rw [(hclsReps_eq α).1, (hclsReps_eq β).1] at hgf
      simp only [crossTwoFanRawGB_eq_flatMap, List.mem_flatMap, List.mem_filterMap] at hgf
      obtain ⟨y, hy, z, hz, hopt⟩ := hgf
      have hyn : y < n := ((hclsReps_eq α).2.2.2.1 y hy).2
      have hzn : z < n := ((hclsReps_eq β).2.2.2.1 z hz).2
      have hyz_ne : y ≠ z := (hcls_sep α β hαβ y ((hclsReps_eq α).2.2.2.1 y hy).1
        z ((hclsReps_eq β).2.2.2.1 z hz).1).1
      cases hc : netIsComplete n m net y z
      · rw [hc] at hopt; dsimp at hopt
        cases hf : netFindTwoFan n m net y z with
        | none => rw [hf] at hopt; cases hopt
        | some ab =>
          rw [hf] at hopt; dsimp at hopt; obtain ⟨ham, hbm, _, _, hfan_eq⟩ :=
            (netFindTwoFan_spec hpc ⟨y, hyn⟩ ⟨z, hzn⟩).1 ab hf
          let a : D := idxToDom ⟨ab.1, ham⟩; let b : D := idxToDom ⟨ab.2, hbm⟩
          have hdla : dl.getD ab.1 0 = (a : ℚ) := domList_getD_eq ham
          have hdlb : dl.getD ab.2 0 = (b : ℚ) := domList_getD_eq hbm
          have hm_ge2 : 2 ≤ m := by
            have h2 := ((hclsReps_eq α).2.2.2.2.1 y ((hclsReps_eq α).2.2.2.1 y hy).1).2
            have hnd : (netDomIndices n m net y).Nodup := List.nodup_range.filter _
            have hle : (netDomIndices n m net y).length ≤ m := by
              rw [← List.toFinset_card_of_nodup hnd]
              exact (Finset.card_le_card fun x hx ↦ Finset.mem_range.2
                (List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hx)).1)).trans_eq
                (Finset.card_range m)
            omega
          have h2_fac : 2 ≤ m.factorial := hm_ge2.trans (Nat.self_le_factorial m)
          have hvan_ab : ∀ φ ∈ C.solutions, (φ ⟨y, hyn⟩ : ℚ) = a ∨ (φ ⟨z, hzn⟩ : ℚ) = b := by
            intro φ hφ
            have hmem := (hsol φ).1 hφ ⟨y, hyn⟩ ⟨z, hzn⟩
            rw [hfan_eq] at hmem
            rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl (congrArg Subtype.val (Set.mem_singleton_iff.1 h1))
            · exact Or.inr (congrArg Subtype.val (Set.mem_singleton_iff.1 h2))
          rcases lt_or_gt_of_ne hyz_ne with hlt | hgt
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hopt
            subst hopt; rw [hdla, hdlb]
            obtain ⟨hwf, hmv, ⟨tl, hcons⟩, htd⟩ := rawTwoFanPoly_spec hlt hzn (a : ℚ) (b : ℚ)
            refine ⟨hwf, ⟨[y, z], tl, hcons⟩,
              Instance.mem_combinatorialIdeal_iff.2 fun φ hφ ↦ ?_,
              ⟨⟨y, hyn⟩, ⟨z, hzn⟩, a, b, hlt, a.2, b.2, hmv⟩, htd.le.trans h2_fac⟩
            rw [hmv, map_mul, map_sub, map_sub, eval_X, eval_X, eval_C, eval_C]
            rcases hvan_ab φ hφ with h1 | h2
            · simp [h1]
            · simp [h2]
          · simp only [not_lt_of_gt hgt, hgt, ↓reduceIte, Option.some.injEq] at hopt
            subst hopt; rw [hdla, hdlb]
            obtain ⟨hwf, hmv, ⟨tl, hcons⟩, htd⟩ := rawTwoFanPoly_spec hgt hyn (b : ℚ) (a : ℚ)
            refine ⟨hwf, ⟨[z, y], tl, hcons⟩,
              Instance.mem_combinatorialIdeal_iff.2 fun φ hφ ↦ ?_,
              ⟨⟨z, hzn⟩, ⟨y, hyn⟩, b, a, hgt, b.2, a.2, hmv⟩, htd.le.trans h2_fac⟩
            rw [hmv, map_mul, map_sub, map_sub, eval_X, eval_X, eval_C, eval_C]
            rcases hvan_ab φ hφ with h1 | h2
            · simp [h1]
            · simp [h2]
      · rw [hc] at hopt; cases hopt
    have hrawAll_spec : ∀ g ∈ rawAll,
        RawPoly.WF n g ∧ (∃ q tl, g = (q, 1) :: tl) ∧
        rawToMvPoly n g ∈ C.combinatorialIdeal ∧
        (rawToMvPoly n g).totalDegree ≤ m.factorial := by
      intro g hg
      have h1_fac : 1 ≤ m.factorial := Nat.factorial_pos m
      rcases List.mem_append.1 hg with h123 | h4
      · rcases List.mem_append.1 h123 with h12 | h3
        · rcases List.mem_append.1 h12 with h1 | h2
          · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 h1
            have hs := hsing_one pa hpa
            exact ⟨hs.2.2.2.1, ⟨[pa.1], hs.2.2.2.2.1⟩, hs.2.2.2.2.2.1,
              hs.2.2.2.2.2.2.2.le.trans h1_fac⟩
          · obtain ⟨e, he, hge⟩ := List.mem_flatMap.1 h2
            have hs := (hs2_one e he).2.2.2.2.1 g hge
            exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2⟩
        · obtain ⟨xi, hxi, hgx⟩ := List.mem_flatMap.1 h3
          have hs := (hcpc_sp xi hxi).2.2.2.2.2.2.2.1 g hgx
          obtain ⟨q, tl, hge, _, _⟩ := hs.2.1
          exact ⟨hs.1, ⟨q, tl, hge⟩, hs.2.2.2.1, hs.2.2.2.2.2.trans (Nat.self_le_factorial m)⟩
      · have hs := hfan_all g h4
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2⟩
    rw [show dualDiscGB Γ C = (rawAll.map (rawToMvPoly n)).toFinset by
      rw [dualDiscGB_eq_toFinset, show langProjTable Γ = tbl from rfl,
        show instanceToRaw Γ C = ri from rfl, hraw_eq]
      exact canonRawBasis_toFinset_eq fun g hg ↦ (hrawAll_spec g hg).1]
    clear hraw_eq hunsat_case
    set G : Finset (MvPolynomial (Fin n) ℚ) := (rawAll.map (rawToMvPoly n)).toFinset
    have hmem_G : ∀ g ∈ rawAll, rawToMvPoly n g ∈ (G : Set _) := fun g hg ↦
      List.mem_toFinset.2 (List.mem_map_of_mem hg)
    have hG_props : ∀ f ∈ G,
        f ≠ 0 ∧ _root_.MonomialOrder.degLex.Monic f ∧ f.totalDegree ≤ m.factorial := by
      intro f hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf)
      obtain ⟨hwf, ⟨q, tl, rfl⟩, _, htd⟩ := hrawAll_spec g hg
      obtain ⟨hnz, _, hlc, _⟩ := rawToMvPoly_cons_leading hwf
      exact ⟨hnz, hlc, htd⟩
    have hG_ideal : ∀ f ∈ (G : Set _), f ∈ C.combinatorialIdeal := fun f hf ↦ by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf)
      exact (hrawAll_spec g hg).2.2.1
    refine ⟨(_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun _ _ hg0 ↦ isUnit_iff_ne_zero.2
        (_root_.MonomialOrder.leadingCoeff_ne_zero_iff.2 hg0))).2 ⟨hG_ideal, ?_⟩, hG_props⟩
    · intro f hf hf0
      by_contra hnone; push Not at hnone
      obtain ⟨q, rem, hfq, hqdeg, hrem_ndiv⟩ := _root_.MonomialOrder.degLex.div_set
        (B := (G : Set _)) (fun g hg ↦ isUnit_iff_ne_zero.2 <|
          _root_.MonomialOrder.leadingCoeff_ne_zero_iff.2 (hG_props g hg).1) f
      have hrem_mem : rem ∈ C.combinatorialIdeal := by
        rw [eq_sub_of_add_eq' hfq.symm]; refine C.combinatorialIdeal.sub_mem hf ?_
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact C.combinatorialIdeal.sum_mem fun b _ ↦ by
          rw [smul_eq_mul]; exact C.combinatorialIdeal.mul_mem_left _ (hG_ideal b.1 b.2)
      have hrem0 : rem = 0 := by
        by_contra hrem_nz
        have hnot_lm : ∀ g ∈ rawAll, ∀ γ ∈ rem.support, ∀ q tl, g = (q, 1) :: tl →
            ¬ rawToMonom n q ≤ γ := fun g hg γ hγ q tl hge hle ↦ by
          have hwf' : RawPoly.WF n ((q, (1 : ℚ)) :: tl) := hge ▸ (hrawAll_spec g hg).1
          obtain ⟨_, hgd, _, _⟩ := rawToMvPoly_cons_leading hwf'
          exact hrem_ndiv γ hγ _ (hge ▸ hmem_G g hg) (hgd ▸ hle)
        have hvar_rep : ∀ γ ∈ rem.support, ∀ p ∈ γ.support, ∃ α : Fin t, p.1 ∈ clsReps α := by
          intro γ hγ p hp
          have hp_pos : 1 ≤ γ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)
          have hle_p : rawToMonom n [p.1] ≤ γ := fun v ↦ by
            rw [rawToMonom_apply]
            by_cases hv : v = p
            · subst hv; simpa using hp_pos
            · simp [show p.1 ≠ v.1 from fun h ↦ hv (Fin.ext h.symm)]
          set sz := (netDomIndices n m net p.1).length; have hsz_pos : 1 ≤ sz := by
            obtain ⟨x, hx⟩ := hdom_ne p
            have hm := (mem_netDomIndices_iff p (domToIdx x).1).2
              ⟨(domToIdx x).2, by rwa [idxToDom_domToIdx]⟩
            exact List.length_pos_of_mem hm
          by_cases hsz1 : sz = 1
          · exfalso
            let pa := (p.1, (netDomIndices n m net p.1).headD 0)
            have hpa : pa ∈ singletonRawVars n m net :=
              List.mem_map.2 ⟨p.1, List.mem_filter.2 ⟨List.mem_range.2 p.2,
                decide_eq_true hsz1⟩, rfl⟩
            obtain ⟨tl, hcons⟩ := (hsing_one pa hpa).2.2.2.2.1
            have hgm : rawDomainPoly pa.1 [dl.getD pa.2 0] ∈ rawAll :=
              List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_map_of_mem hpa)))
            exact hnot_lm _ hgm γ hγ [p.1] tl hcons hle_p
          · by_cases hsz2 : sz = 2
            · have hsz2' : (netDomIndices C.numVars D.card net p.1).length = 2 := hsz2
              obtain ⟨e, he, hpe⟩ := hs2_cov p.1 ⟨p.2, by rw [hsz2'], Or.inr (by rw [hsz2'])⟩
              by_cases hpr : p.1 = e.getLastD 0
              · have he' : e ∈ s2Cls := he
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
                have hi' : i < s2Reps.length := by rw [List.length_map]; exact hi
                have hi_all : i < (s2Reps ++ cpcReps).length := by
                  rw [List.length_append]; omega
                refine ⟨⟨i, hi_all⟩, ?_⟩
                change p.1 ∈ (s2Reps ++ cpcReps)[i]'hi_all
                rw [List.getElem_append_left hi']; simp [s2Reps, hpr]
              · exfalso
                obtain ⟨g, hge, tl, hcons⟩ := (hs2_one e he).2.2.2.2.2 p.1 hpe hpr
                have hgm : g ∈ rawAll := List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hge⟩)))
                exact hnot_lm g hgm γ hγ [p.1] tl hcons hle_p
            · have hsz3 : 3 ≤ (netDomIndices n m net p.1).length := by
                change 3 ≤ sz; omega
              obtain ⟨xi, hxi, hpxi⟩ := hcpc_cov p.1 ⟨p.2, hsz3, Or.inl rfl⟩
              have hsp := hcpc_sp xi hxi
              rcases hsp.2.2.2.2.2.1 p.1 hpxi with hpY | ⟨r', _, hjr, _, _⟩
              · have hxi' : xi ∈ cpcCls := hxi
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxi'
                let α : Fin t := ⟨s2Cls.length + k, by rw [hallCls_eq]; omega⟩
                have hs2le : s2Reps.length ≤ α.1 := by
                  rw [List.length_map]; exact Nat.le_add_right _ _
                refine ⟨α, ?_⟩
                change p.1 ∈ (s2Reps ++ cpcReps)[α.1]
                rw [List.getElem_append_right hs2le]
                simpa [α, s2Reps, cpcReps] using hpY
              · exfalso
                let glin : RawPoly := [([p.1], (1 : ℚ)), ([r'], (-1 : ℚ))]
                have hgx : glin ∈ cpcClassRawGB D n net xi :=
                  List.mem_append_right _ (List.mem_map_of_mem hjr)
                have hgm : glin ∈ rawAll := List.mem_append_left _
                  (List.mem_append_right _ (List.mem_flatMap.2 ⟨xi, hxi, hgx⟩))
                exact hnot_lm glin hgm γ hγ [p.1] [([r'], -1)] rfl hle_p
        let clsEmb : ∀ α : Fin t, Fin (clsReps α).length → Fin n := fun α i ↦
          ⟨(clsReps α)[i.1], ((hclsReps_eq α).2.2.2.1 _ (List.getElem_mem i.2)).2⟩
        let locR : ∀ α : Fin t, Set (Fin (clsReps α).length → ℚ) := fun α ↦
          {v | ∃ φ ∈ C.solutions, ∀ i, v i = (φ (clsEmb α i) : ℚ)}
        have hlocR_ne : ∀ α, (locR α).Nonempty := fun α ↦
          let ⟨φ, hφ⟩ := hsol_ne; ⟨fun i ↦ (φ (clsEmb α i) : ℚ), φ, hφ, fun _ ↦ rfl⟩
        let locB : Fin t → List RawMonom := fun α ↦
          if h : α.1 < s2Cls.length then [[], [0]]
          else
            let xi := cpcCls[α.1 - s2Cls.length]'(by omega)
            let Y := clsReps α
            let pts := (cpcIdxPts n m net xi Y).map fun row ↦ row.map fun a ↦ dl.getD a 0
            (fglmRun Y.length pts).2
        have hlocB_spec : ∀ α : Fin t,
            [] ∈ locB α ∧
            (∀ γ ∈ rem.support, monomToRaw (restrictMonom (clsReps α) γ) ∈ locB α) ∧
            (∀ Q : MvPolynomial (Fin (clsReps α).length) ℚ,
              (∀ μ ∈ Q.support, monomToRaw μ ∈ locB α) →
              (∀ v ∈ locR α, eval v Q = 0) → Q = 0) := by
          intro α
          by_cases h : α.1 < s2Cls.length
          · have hs2len : α.1 < s2Reps.length := by simpa [s2Reps] using h
            set e := s2Cls[α.1]; have he_mem : e ∈ s2Cls := List.getElem_mem h
            set r := e.getLastD 0; have hcr : clsReps α = [r] := by
              change (s2Reps ++ cpcReps)[α.1] = [r]
              rw [List.getElem_append_left hs2len]; simp [s2Reps, e, r]
            have hlen1 : (clsReps α).length = 1 := by simp [hcr]
            obtain ⟨_, hr_n, _, hdom_ex, _, _⟩ := hs2_one e he_mem
            obtain ⟨b₁, b₂, hb_ne, hdom_r, hdomg_mem, _⟩ := hdom_ex hr_n
            have h0_lt : 0 < (clsReps α).length := by omega
            have h0_emb : clsEmb α ⟨0, h0_lt⟩ = ⟨r, hr_n⟩ := by
              apply Fin.ext; simp [clsEmb, hcr]
            refine ⟨by simp [locB, h], fun γ hγ ↦ ?_, fun Q hQ hQ0 ↦ ?_⟩
            · simp only [locB, dite_eq_left h]
              have happ : (restrictMonom (clsReps α) γ) ⟨0, h0_lt⟩ = γ (clsEmb α ⟨0, h0_lt⟩) :=
                (restrictMonom_spec (hclsReps_eq α).2.2.1
                  (fun y hy ↦ ((hclsReps_eq α).2.2.2.1 y hy).2)).2.1 γ ⟨0, h0_lt⟩
              rw [h0_emb] at happ; have hlt2 : γ ⟨r, hr_n⟩ < 2 := by
                by_contra hge2
                obtain ⟨_, _, ⟨tl, hcons⟩, _⟩ := rawDomainPoly_spec hr_n
                  [dl.getD ((netDomIndices n m net r).getD 0 0) 0,
                   dl.getD ((netDomIndices n m net r).getD 1 0) 0]
                have hgm : _ ∈ rawAll := List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he_mem, hdomg_mem⟩)))
                apply hnot_lm _ hgm γ hγ [r, r] tl hcons
                have : rawToMonom n [r, r] = Finsupp.single ⟨r, hr_n⟩ 2 := by
                  ext x; rw [rawToMonom_apply]
                  by_cases hx : x = ⟨r, hr_n⟩
                  · subst hx; simp
                  · have hne_rx : (⟨r, hr_n⟩ : Fin n) ≠ x := Ne.symm hx
                    have hne_val : r ≠ x.1 := fun h ↦ hx (Fin.ext h.symm)
                    simp [hne_rx, hne_val]
                rw [this, Finsupp.single_le_iff]; omega
              set μ := restrictMonom (clsReps α) γ
              have h01 : μ ⟨0, h0_lt⟩ = 0 ∨ μ ⟨0, h0_lt⟩ = 1 := by omega
              rcases h01 with h0 | h1
              · have hμ0 : μ = rawToMonom _ [] := by
                  ext ⟨i, hi⟩; obtain rfl : i = 0 := by omega
                  simpa [rawToMonom_nil] using h0
                rw [hμ0, monomToRaw_rawToMonom ⟨.nil, by simp⟩]; simp
              · have hμ1 : μ = rawToMonom _ [0] := by
                  ext ⟨i, hi⟩; obtain rfl : i = 0 := by omega
                  simpa [rawToMonom_apply] using h1
                rw [hμ1, monomToRaw_rawToMonom ⟨List.pairwise_singleton _ _,
                  by simp [hlen1]⟩]; simp
            · simp only [locB, dite_eq_left h] at hQ
              let i₀ : Fin (clsReps α).length := ⟨0, h0_lt⟩
              have hQ_lin : Q =
                MvPolynomial.C (Q.coeff 0) +
                  MvPolynomial.C (Q.coeff (Finsupp.single i₀ 1)) * X i₀ := by
                ext μ
                by_cases h0 : μ = 0
                · subst h0
                  have hne : Finsupp.single i₀ 1 ≠ (0 : Fin _ →₀ ℕ) :=
                    Finsupp.single_ne_zero.2 one_ne_zero
                  simp [coeff_C, coeff_C_mul, coeff_X, hne]
                · by_cases h1 : μ = Finsupp.single i₀ 1
                  · subst h1
                    have hne : (0 : Fin _ →₀ ℕ) ≠ Finsupp.single i₀ 1 :=
                      (Finsupp.single_ne_zero.2 one_ne_zero).symm
                    simp [coeff_C, coeff_C_mul, coeff_X, hne]
                  · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
                      coeff_C_mul, coeff_X, Ne.symm h0, Ne.symm h1, ↓reduceIte, mul_zero, add_zero]
                    by_contra hnz
                    have hm := hQ μ (mem_support_iff.2 hnz)
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with he | he
                    · apply h0; rw [← rawToMonom_monomToRaw μ, he, rawToMonom_nil]
                    · apply h1; rw [← rawToMonom_monomToRaw μ, he]
                      ext ⟨i, hi⟩; obtain rfl : i = 0 := by omega
                      simp [rawToMonom_apply, i₀]
              have hr_dom : netDom C.numVars net ⟨r, hr_n⟩ = {b₁, b₂} := hdom_r
              obtain ⟨φ₁, hφ₁, he₁⟩ := Set.ext_iff.1 (hdom_eq ⟨r, hr_n⟩).2 b₁ |>.1
                (by rw [hr_dom]; simp)
              obtain ⟨φ₂, hφ₂, he₂⟩ := Set.ext_iff.1 (hdom_eq ⟨r, hr_n⟩).2 b₂ |>.1
                (by rw [hr_dom]; simp)
              have hv₁ := hQ0 (fun i ↦ (φ₁ (clsEmb α i) : ℚ)) ⟨φ₁, hφ₁, fun _ ↦ rfl⟩
              have hv₂ := hQ0 (fun i ↦ (φ₂ (clsEmb α i) : ℚ)) ⟨φ₂, hφ₂, fun _ ↦ rfl⟩
              have hφ₁0 : φ₁ (clsEmb α i₀) = b₁ := by
                rw [show i₀ = ⟨0, h0_lt⟩ from rfl, h0_emb]; exact he₁
              have hφ₂0 : φ₂ (clsEmb α i₀) = b₂ := by
                rw [show i₀ = ⟨0, h0_lt⟩ from rfl, h0_emb]; exact he₂
              rw [hQ_lin] at hv₁ hv₂
              simp only [map_add, map_mul, eval_C, eval_X, hφ₁0, hφ₂0] at hv₁ hv₂
              have hbq : (b₁ : ℚ) ≠ (b₂ : ℚ) := fun he ↦ hb_ne (Subtype.ext he)
              have hc1 : Q.coeff (Finsupp.single i₀ 1) = 0 := by
                have hsub : Q.coeff (Finsupp.single i₀ 1) * ((b₁ : ℚ) - (b₂ : ℚ)) = 0 := by
                  linarith
                exact (mul_eq_zero.1 hsub).resolve_right (sub_ne_zero.2 hbq)
              have hc0 : Q.coeff 0 = 0 := by rw [hc1, zero_mul, add_zero] at hv₁; exact hv₁
              rw [hQ_lin, hc0, hc1, map_zero, zero_mul, add_zero]
          · set k := α.1 - s2Cls.length
            have hk : k < cpcCls.length := by omega
            have hs2le : s2Reps.length ≤ α.1 := by rw [List.length_map]; omega
            set xi := cpcCls[k]; have hxi_mem : xi ∈ cpcCls := List.getElem_mem hk
            have hcr : clsReps α = (cpcColumnSplit n m net xi).2 := by
              change (s2Reps ++ cpcReps)[α.1] = _
              rw [List.getElem_append_right hs2le]
              simp [s2Reps, cpcReps, xi, k]
            have hsp := hcpc_sp xi hxi_mem
            obtain ⟨hlookup, _, hnil, hBtest, hBlin, _⟩ := hsp.2.2.2.2.2.2
            have hlocB_eq : locB α = (fglmRun (cpcColumnSplit n m net xi).2.length
                ((cpcIdxPts n m net xi (cpcColumnSplit n m net xi).2).map fun row ↦
                  row.map fun a ↦ dl.getD a 0)).2 := by
              simp [locB, dite_eq_right h, hcr, xi, k, dl]
            refine ⟨hlocB_eq ▸ hnil, fun γ hγ ↦ ?_, fun Q hQ hQ0 ↦ ?_⟩
            · rw [hlocB_eq]
              have hrm_eq : monomToRaw (restrictMonom (clsReps α) γ) =
                  monomToRaw (restrictMonom (cpcColumnSplit n m net xi).2 γ) := by
                rw [hcr]
              rw [hrm_eq]
              refine hBtest γ fun gl hgl hle ↦ ?_
              have hgx : embedRawPoly (cpcColumnSplit n m net xi).2 gl ∈
                  cpcClassRawGB D n net xi := by
                rw [cpcClassRawGB_eq_append]
                refine List.mem_append_left _ ?_
                rw [hlookup]; exact List.mem_map_of_mem hgl
              have hgm : _ ∈ rawAll := List.mem_append_left _
                (List.mem_append_right _ (List.mem_flatMap.2 ⟨xi, hxi_mem, hgx⟩))
              obtain ⟨_, ⟨q, tl, hcons⟩, _, _⟩ := hrawAll_spec _ hgm
              have hq_eq : q = embedRawMonom (cpcColumnSplit n m net xi).2
                  (gl.headD ([], 0)).1 := by
                cases gl with
                | nil => simp [embedRawPoly_nil] at hcons
                | cons hd tl' => exact (Prod.mk.inj (List.cons.inj hcons).1).1.symm
              exact hnot_lm _ hgm γ hγ q tl hcons (hq_eq ▸ hle)
            · have hlin_aux : ∀ (L : List ℕ) (hL : L = (cpcColumnSplit n m net xi).2)
                  (hLt : ∀ y ∈ L, y < n) (Q' : MvPolynomial (Fin L.length) ℚ),
                  (∀ μ ∈ Q'.support, monomToRaw μ ∈
                    (fglmRun (cpcColumnSplit n m net xi).2.length
                      ((cpcIdxPts n m net xi (cpcColumnSplit n m net xi).2).map fun row ↦
                        row.map fun a ↦ dl.getD a 0)).2) →
                  (∀ φ ∈ C.solutions,
                    eval (fun i : Fin L.length ↦ (φ ⟨L[i.1], hLt _ (List.getElem_mem i.2)⟩ : ℚ))
                      Q' = 0) → Q' = 0 := by
                intro L hL hLt Q' hQ' hQ0'
                subst hL
                exact hBlin Q' hQ' fun φ hφ ↦ by
                  have hfeq : (fun i : Fin (cpcColumnSplit C.numVars D.card net xi).2.length ↦
                      if hlt : (cpcColumnSplit C.numVars D.card net xi).2[i.1] < C.numVars
                        then (φ ⟨(cpcColumnSplit C.numVars D.card net xi).2[i.1], hlt⟩ : ℚ)
                        else 0) =
                    (fun i ↦ (φ ⟨(cpcColumnSplit n m net xi).2[i.1],
                      hLt _ (List.getElem_mem i.2)⟩ : ℚ)) :=
                    funext fun i ↦ dite_eq_left (hLt _ (List.getElem_mem i.2))
                  rw [hfeq]; exact hQ0' φ hφ
              exact hlin_aux (clsReps α) hcr
                (fun y hy ↦ ((hclsReps_eq α).2.2.2.1 y hy).2) Q
                (fun μ hμ ↦ hlocB_eq ▸ hQ μ hμ)
                (fun φ hφ ↦ hQ0 _ ⟨φ, hφ, fun _ ↦ rfl⟩)
        have hcls_cov : ∀ q : Fin n, 2 ≤ (netDomIndices n m net q.1).length →
            ∃ δ : Fin t, q.1 ∈ clsVars δ := fun q hsz ↦ by
          by_cases hsz2 : (netDomIndices n m net q.1).length = 2
          · have h2' : (netDomIndices C.numVars D.card net q.1).length = 2 := hsz2
            obtain ⟨e, he, hqe⟩ := hs2_cov q.1 ⟨q.2, h2'.ge, Or.inr h2'.le⟩
            have he' : e ∈ s2Cls := he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
            exact ⟨⟨i, by rw [hallCls_eq]; omega⟩, by simpa [clsVars, dite_eq_left hi] using hqe⟩
          · have h3' : 3 ≤ (netDomIndices C.numVars D.card net q.1).length := by
              change 3 ≤ (netDomIndices n m net q.1).length; omega
            obtain ⟨xi, hxi, hqxi⟩ := hcpc_cov q.1 ⟨q.2, h3', Or.inl rfl⟩
            have hxi' : xi ∈ cpcCls := hxi; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxi'
            have hnot : ¬ s2Cls.length + k < s2Cls.length := by omega
            exact ⟨⟨s2Cls.length + k, by rw [hallCls_eq]; omega⟩,
              by simpa [clsVars, dite_eq_right hnot] using hqxi⟩
        have hno_fan : ∀ γ ∈ rem.support, ∀ α β : Fin t, α.1 < β.1 →
            ∀ g ∈ crossTwoFanRawGB dl n m net (clsReps α) (clsReps β),
            ∀ q tl, g = (q, 1) :: tl → ¬rawToMonom n q ≤ γ := fun γ hγ α β hlt g hg q tl hge ↦
          hnot_lm g (List.mem_append_right _ <| List.mem_flatMap.2 ⟨α.1, List.mem_range.2 α.2,
            List.mem_flatMap.2 ⟨β.1, List.mem_filter.2 ⟨List.mem_range.2 β.2, decide_eq_true hlt⟩,
              by rwa [(hclsReps_eq α).1, (hclsReps_eq β).1]⟩⟩) γ hγ q tl hge
        exact false_of_rem_cls_decomp C net hsol_ne hpc hdom_eq hrel_eq hsol allReps clsVars
          clsReps hclsReps_eq hcls_sep hcross_dich hcls_cov hrem_nz hrem_mem hvar_rep hno_fan
          locB hlocB_spec
      have hfq0 : f = Finsupp.linearCombination (MvPolynomial (Fin n) ℚ)
          (fun b : (G : Set _) ↦ b.1) q := by simpa [hrem0] using hfq
      obtain ⟨b, hb, hbz, hble⟩ := exists_degree_le_of_eq_linComb hf0 q hfq0 hqdeg
      exact hnone b hb hbz hble

/-- **Theorem 1.3** (`thm:main_dualdisc`, `main.tex:120–123`):
Let `Γ : Language D` be a constraint language over a finite domain `D : Finset ℚ` that is closed
under the dual discriminator polymorphism. There is an algorithm (`dualDiscRawGB`) that, for every
instance `C : Instance Γ` of `CSP(Γ)`, computes in time polynomial in the number of variables
`n = C.numVars` (and in `ComputableInPolyTime`) a `degLex` Gröbner basis of the combinatorial
ideal `C.combinatorialIdeal` whose polynomials all have total degree at most `|D|!`. -/
theorem thm_main_dualdisc {D : Finset ℚ} (Γ : Language D) (hΓ : Γ.IsDualDiscriminatorClosed) :
    ComputableInPolyTime (fun C ↦ dualDiscRawGB D (langProjTable Γ) (instanceToRaw Γ C))
      (encInstance Γ) (encList encRawPoly) ∧
    (∃ C_Γ k_Γ : ℕ,
      ComputableInTimeAndSpace (fun C ↦ dualDiscRawGB D (langProjTable Γ) (instanceToRaw Γ C))
        (encInstance Γ) (encList encRawPoly)
        (fun C ↦ C_Γ * (C.numVars + 1) ^ k_Γ)
        (fun C ↦ C_Γ * (C.numVars + 1) ^ k_Γ)) ∧
    (∀ C : Instance Γ,
      _root_.MonomialOrder.degLex.IsGroebnerBasis
        (dualDiscGB Γ C : Set (MvPolynomial (Fin C.numVars) ℚ)) C.combinatorialIdeal ∧
      (∀ g ∈ dualDiscGB Γ C, g.totalDegree ≤ D.card.factorial)) := by
  obtain ⟨tFn, sFn, ht_pb, hs_pb, hts⟩ := (polytime_dualDiscRawGB Γ).2
  obtain ⟨c₁t, k₁t, htle⟩ := Cslib.polynomiallyBounded_iff_le.1 ht_pb
  obtain ⟨c₁s, k₁s, hsle⟩ := Cslib.polynomiallyBounded_iff_le.1 hs_pb
  let c₁ := max c₁t c₁s
  let k₁ := max k₁t k₁s
  obtain ⟨_, c₂, k₂, hlen⟩ := length_encInstance_poly_numVars Γ
  have hmono_bound : ∃ C_Γ k_Γ : ℕ, ∀ C : Instance Γ,
      c₁ * ((encInstance Γ C).length + 1) ^ k₁ ≤ C_Γ * (C.numVars + 1) ^ k_Γ := by
    refine ⟨c₁ * (c₂ + 1) ^ k₁, k₂ * k₁, fun C ↦ ?_⟩
    have h1 : (encInstance Γ C).length + 1 ≤ (c₂ + 1) * (C.numVars + 1) ^ k₂ := by
      have hpow : 1 ≤ (C.numVars + 1) ^ k₂ := Nat.one_le_pow k₂ _ (Nat.succ_pos _)
      have hl := hlen C; nlinarith
    calc c₁ * ((encInstance Γ C).length + 1) ^ k₁
        ≤ c₁ * ((c₂ + 1) * (C.numVars + 1) ^ k₂) ^ k₁ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k₁)
      _ = c₁ * (c₂ + 1) ^ k₁ * (C.numVars + 1) ^ (k₂ * k₁) := by rw [mul_pow, ← pow_mul]; ring
  obtain ⟨C_Γ, k_Γ, hbnd⟩ := hmono_bound
  have hLpos : ∀ C : Instance Γ, 0 < (encInstance Γ C).length + 1 := fun _ ↦ Nat.succ_pos _
  refine ⟨(polytime_dualDiscRawGB Γ).2,
    ⟨C_Γ, k_Γ, hts.mono
      (fun C ↦ (htle _).trans ((Nat.mul_le_mul (le_max_left c₁t c₁s)
        (Nat.pow_le_pow_right (hLpos C) (le_max_left k₁t k₁s))).trans (hbnd C)))
      (fun C ↦ (hsle _).trans ((Nat.mul_le_mul (le_max_right c₁t c₁s)
        (Nat.pow_le_pow_right (hLpos C) (le_max_right k₁t k₁s))).trans (hbnd C)))⟩,
    fun C ↦ ?_⟩
  obtain ⟨hGB, hdeg⟩ := dualDiscGB_isGroebnerBasis hΓ C
  exact ⟨hGB, fun g hg ↦ (hdeg g hg).2.2⟩

/-- **Theorem 4.6** (`thm:majority_maintheorem`, `main.tex:1089–1092`):
Let `Γ : Language D` be a constraint language over a finite domain `D : Finset ℚ` closed under the
dual discriminator polymorphism. A `degLex` Gröbner basis for the combinatorial ideal `I_C` of any
instance `C` of `CSP(Γ)` can be calculated in polynomial time. -/
theorem thm_majority_maintheorem {D : Finset ℚ} (Γ : Language D)
    (hΓ : Γ.IsDualDiscriminatorClosed) :
    ∃ compute : Instance Γ → List RawPoly,
      ComputableInPolyTime compute (encInstance Γ) (encList encRawPoly) ∧
      ∀ C : Instance Γ,
        _root_.MonomialOrder.degLex.IsGroebnerBasis
          (((compute C).map (rawToMvPoly C.numVars)).toFinset : Set _)
          C.combinatorialIdeal :=
  ⟨_, (thm_main_dualdisc Γ hΓ).1, fun C ↦ ((thm_main_dualdisc Γ hΓ).2.2 C).1⟩



end DualDiscMainTheorem

end Papers.arxiv_2410_22102
