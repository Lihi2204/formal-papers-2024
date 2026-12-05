module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2407_09097.HomOrLift
public import Papers.arxiv_2407_09097.CosetCSPMain
public import Papers.arxiv_2407_09097.DatalogThreeCol
public import Papers.arxiv_2407_09097.DatalogLinear
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limitations of Affine Integer Relaxations (Theorems 5.2, 5.5, 5.7, 1.1, and Conjecture 5.1)

This module proves the negative headline theorems of Sections 1 and 5:
- **Theorem 5.2 (`thm_z_affine_does_not_solve_bounded_color_class`)**: `ℤ`-affine `k`-consistency
  does not solve `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])` for any sublinear `k ∈ o(n)` (nor any constant `k`).
- **Unconditional refutation of Conjecture 5.1 (`not_dalmauOprsalConjecture`)**: combining
  Theorem 5.2, Lemma 5.3 (`lem_not_datalog_reducible`), and Dalmau–Opršal soundness.
- **Theorem 5.5 (`thm_BLP_does_not_solve_bounded_color_class`)**: neither `BA^k` (for any
  `k ∈ o(n)`) nor `BLP+AIP` (`BA^1`) solves `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])`.
- **Theorem 5.7 (`thm_clap_does_not_solve_all`)**: `CLAP` does not solve
  `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])`.
- **Theorem 1.1 (`thm_mainResultInformal`)**: the explicit `7`-element Maltsev template
  `OR_T[ℤ_2^[3], ℤ_3^[3]]` defeats all four relaxations.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset

/-! ### Abbreviations for the `7`-Element Maltsev Counterexample `OR_T[ℤ_2^[3], ℤ_3^[3]]` -/

/-- Vocabulary of `OR_T[ℤ_2^[3], ℤ_3^[3]]` and `OR_NPC[ℤ_2^[3], ℤ_3^[3]]`. -/
abbrev Z2Z3OrLang : Language.{0, 0} :=
  orLang (CosetLang (Multiplicative (ZMod 2)) 3) (CosetLang (Multiplicative (ZMod 3)) 3)

/-- Carrier of `OR_T[ℤ_2^[3], ℤ_3^[3]]` and `OR_NPC[ℤ_2^[3], ℤ_3^[3]]` (`7` elements). -/
abbrev Z2Z3OrElem : Type :=
  OrElem (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))

private theorem finite_cosetLang_rels (Γ : Type) [Finite Γ] [Group Γ] (r : ℕ) :
    Finite (Σ k, (CosetLang Γ r).Relations k) := by
  classical
  let f : (Σ k, (CosetLang Γ r).Relations k) →
      (Σ k : Fin (r + 1), Set (Fin k.1 → Γ)) :=
    fun ⟨k, R⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le R.2.2.1⟩, R.1⟩
  exact Finite.of_injective f fun ⟨k₁, R₁⟩ ⟨k₂, R₂⟩ h ↦ by
    have hk : k₁ = k₂ := congrArg (fun s ↦ s.1.1) h
    subst hk
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))

private abbrev z2Coset := cosetTemplate (Multiplicative (ZMod 2)) 3
private abbrev z3Coset := cosetTemplate (Multiplicative (ZMod 3)) 3

private theorem finZ2Rels : Finite (Σ k, (CosetLang (Multiplicative (ZMod 2)) 3).Relations k) :=
  finite_cosetLang_rels (Multiplicative (ZMod 2)) 3

private theorem finZ3Rels : Finite (Σ k, (CosetLang (Multiplicative (ZMod 3)) 3).Relations k) :=
  finite_cosetLang_rels (Multiplicative (ZMod 3)) 3

private theorem finite_orLang_rels {L₁ L₂ : Language.{0, 0}}
    [Finite (Σ k, L₁.Relations k)] [Finite (Σ k, L₂.Relations k)] :
    Finite (Σ k, (orLang L₁ L₂).Relations k) := by
  let f : (Σ k, (orLang L₁ L₂).Relations k) →
      (Σ k, L₁.Relations k) ⊕ (Σ k, L₂.Relations k) ⊕ Unit := fun
    | ⟨k, .left R₁⟩ => .inl ⟨k, R₁⟩
    | ⟨k, .right R₂⟩ => .inr (.inl ⟨k, R₂⟩)
    | ⟨2, .sep⟩ => .inr (.inr ())
  refine Finite.of_injective f fun ⟨k₁, R₁⟩ ⟨k₂, R₂⟩ h ↦ ?_
  cases R₁ <;> cases R₂ <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, hR⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq hR; rfl
  · obtain ⟨rfl, hR⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq hR; rfl
  · rfl

private theorem arity_z2z3OrLang_le {r : ℕ} (h : Nonempty (Z2Z3OrLang.Relations r)) : r ≤ 3 := by
  obtain ⟨R⟩ := h
  cases R with
  | left R₁ => exact R₁.2.2.1
  | right R₂ => exact R₂.2.2.1
  | sep => omega

private def orTractableIsRob {V : Type} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (lam2 : V → Multiplicative (ZMod 2))
    (lam3 : V → Multiplicative (ZMod 3)) (K : ℕ)
    (X : {Z : Finset (G.edgeSet ⊕ G.edgeSet) // Z.card ≤ K})
    (g : let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
           cosetTemplate (Multiplicative (ZMod 2)) 3
         let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
           cosetTemplate (Multiplicative (ZMod 3)) 3
         let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
         let _ : Z2Z3OrLang.Structure (G.edgeSet ⊕ G.edgeSet) :=
           @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
             (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet G.edgeSet
             (tseitinStruct H lam2) (tseitinStruct H lam3)
         PartialHom Z2Z3OrLang (B := G.edgeSet ⊕ G.edgeSet) (A := Z2Z3OrElem) X.1) : Prop :=
  let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
    cosetTemplate (Multiplicative (ZMod 2)) 3
  let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
    cosetTemplate (Multiplicative (ZMod 3)) 3
  let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
  let strB2 := tseitinStruct H lam2
  let strB3 := tseitinStruct H lam3
  (∃ (hL : ∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
      ∃ a₁, g ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁),
    IsRobustlyConsistent H lam2
      (@orExtractLeft _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ _ g hL) ∧
    ∀ b₂ (hb : b₂ ∈ orRightProj X.1), g ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .c2) ∨
  (∃ (hR : ∀ b₂ (hb : b₂ ∈ orRightProj X.1),
      ∃ a₂, g ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂),
    IsRobustlyConsistent H lam3
      (@orExtractRight _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ _ g hR) ∧
    ∀ b₁ (hb : b₁ ∈ orLeftProj X.1), g ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .c1)

private theorem orTractable_clap_accepts {V : Type} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G)
    (lam2 : V → Multiplicative (ZMod 2)) (lam3 : V → Multiplicative (ZMod 3))
    (K : ℕ) (hK3 : 3 ≤ K) (hcard3 : 3 ≤ Fintype.card V)
    (hdeg_n : let _ := Classical.decRel G.Adj; ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    (Ψ2 Ψ3 ΞK :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
      let _ : Z2Z3OrLang.Structure (G.edgeSet ⊕ G.edgeSet) :=
        @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
          (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet G.edgeSet
          (tseitinStruct H lam2) (tseitinStruct H lam3)
      CSPVar Z2Z3OrLang (G.edgeSet ⊕ G.edgeSet) Z2Z3OrElem K → ℚ)
    (hΨ2_supp : ∀ X g, ¬ orTractableIsRob H lam2 lam3 K X g → Ψ2 ⟨X, g⟩ = 0)
    (hΨ3_supp : ∀ X g, ¬ orTractableIsRob H lam2 lam3 K X g → Ψ3 ⟨X, g⟩ = 0)
    (hΞK_supp : ∀ X g, ¬ orTractableIsRob H lam2 lam3 K X g → ΞK ⟨X, g⟩ = 0)
    (hBLP_K :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
      let _ : Z2Z3OrLang.Structure (G.edgeSet ⊕ G.edgeSet) :=
        @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
          (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet G.edgeSet
          (tseitinStruct H lam2) (tseitinStruct H lam3)
      IsBLPSolution K (ipOfWidthK (fun h ↦ (arity_z2z3OrLang_le h).trans hK3)
        (fun v ↦ (1 / 2 : ℚ) * Ψ2 v + (1 / 2 : ℚ) * Ψ3 v)))
    (hAIP_K :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
      let _ : Z2Z3OrLang.Structure (G.edgeSet ⊕ G.edgeSet) :=
        @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
          (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet G.edgeSet
          (tseitinStruct H lam2) (tseitinStruct H lam3)
      IsAIPSolution K (ipOfWidthK (fun h ↦ (arity_z2z3OrLang_le h).trans hK3) ΞK))
    (hsupp_IP_K :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
      let _ : Z2Z3OrLang.Structure (G.edgeSet ⊕ G.edgeSet) :=
        @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
          (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet G.edgeSet
          (tseitinStruct H lam2) (tseitinStruct H lam3)
      ∀ x : IPVar Z2Z3OrLang (G.edgeSet ⊕ G.edgeSet) Z2Z3OrElem K,
        ipOfWidthK (fun h ↦ (arity_z2z3OrLang_le h).trans hK3)
          (fun v ↦ (1 / 2 : ℚ) * Ψ2 v + (1 / 2 : ℚ) * Ψ3 v) x = 0 →
        ipOfWidthK (fun h ↦ (arity_z2z3OrLang_le h).trans hK3) ΞK x = 0)
    (hrob2 : ∀ X : Finset G.edgeSet, X.card ≤ K →
      ∃ f : X → Multiplicative (ZMod 2), IsRobustlyConsistent H lam2 f)
    (hfix2 :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ := tseitinStruct H lam2
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 2)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 2)) X.1),
        IsRobustlyConsistent H lam2 f →
        ∃ Φ : CSPVar (CosetLang (Multiplicative (ZMod 2)) 3) G.edgeSet
            (Multiplicative (ZMod 2)) K → ℚ,
          IsPSolution 2 (widthKSystem (CosetLang (Multiplicative (ZMod 2)) 3)
            G.edgeSet (Multiplicative (ZMod 2)) K) Φ ∧
          (∀ (Y : {Z : Finset G.edgeSet // Z.card ≤ K})
            (g : PartialHom (CosetLang (Multiplicative (ZMod 2)) 3)
              (B := G.edgeSet) (A := Multiplicative (ZMod 2)) Y.1),
            ¬ IsRobustlyConsistent H lam2 g → Φ ⟨Y, g⟩ = 0) ∧
          Φ ⟨X, f⟩ = 1)
    (hfix3 :
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ := tseitinStruct H lam3
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 3)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 3)) X.1),
        IsRobustlyConsistent H lam3 f →
        ∃ Φ : CSPVar (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet
            (Multiplicative (ZMod 3)) K → ℚ,
          IsPSolution 3 (widthKSystem (CosetLang (Multiplicative (ZMod 3)) 3)
            G.edgeSet (Multiplicative (ZMod 3)) K) Φ ∧
          (∀ (Y : {Z : Finset G.edgeSet // Z.card ≤ K})
            (g : PartialHom (CosetLang (Multiplicative (ZMod 3)) 3)
              (B := G.edgeSet) (A := Multiplicative (ZMod 3)) Y.1),
            ¬ IsRobustlyConsistent H lam3 g → Φ ⟨Y, g⟩ = 0) ∧
          Φ ⟨X, f⟩ = 1) :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
    let _ : Z2Z3OrLang.Structure (G.edgeSet ⊕ G.edgeSet) :=
      @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
        (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet G.edgeSet
        (tseitinStruct H lam2) (tseitinStruct H lam3)
    CLAPPrimeAccepts Z2Z3OrLang Z2Z3OrElem (G.edgeSet ⊕ G.edgeSet) := by
  classical
  dsimp only
  let _ := z2Coset; let _ := z3Coset
  let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
  let _ := finZ2Rels; let _ := finZ3Rels
  let _ : Finite (Σ r, Z2Z3OrLang.Relations r) := finite_orLang_rels
  let strB2 : (CosetLang (Multiplicative (ZMod 2)) 3).Structure G.edgeSet := tseitinStruct H lam2
  let strB3 : (CosetLang (Multiplicative (ZMod 3)) 3).Structure G.edgeSet := tseitinStruct H lam3
  let B : Type := G.edgeSet ⊕ G.edgeSet
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype B := inferInstance
  let strB : Z2Z3OrLang.Structure B :=
    @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
      (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet G.edgeSet strB2 strB3
  let _ := strB2; let _ := strB3; let _ := strB
  have harK : ∀ {r : ℕ}, Nonempty (Z2Z3OrLang.Relations r) → r ≤ K :=
    fun h ↦ (arity_z2z3OrLang_le h).trans hK3
  let Ψ_avg : CSPVar Z2Z3OrLang B Z2Z3OrElem K → ℚ :=
    fun v ↦ (1 / 2 : ℚ) * Ψ2 v + (1 / 2 : ℚ) * Ψ3 v
  let _ : DecidableEq B := Classical.decEq B
  let S_rob : CLAPFamily Z2Z3OrLang B Z2Z3OrElem :=
    fun {r} R b ↦ {a | ∃ p : PartialHom Z2Z3OrLang (B := B) (A := Z2Z3OrElem)
        (Finset.univ.image b.1),
      (∀ j : Fin r, p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩ = a.1 j) ∧
      orTractableIsRob H lam2 lam3 K
        ⟨Finset.univ.image b.1, Finset.card_image_le.trans (by simpa using harK ⟨R⟩)⟩ p}
  have hS_stable : IsCLAPStable S_rob := by
    rw [isCLAPStable_iff]
    intro r R b a ha
    obtain ⟨p, hp, hprob⟩ := ha
    let Xb : {Z : Finset B // Z.card ≤ K} :=
      ⟨Finset.univ.image b.1, Finset.card_image_le.trans (by simpa using harK ⟨R⟩)⟩
    have hlift_fix : ∃ Ψ : CSPVar Z2Z3OrLang B Z2Z3OrElem K → ℚ,
        IsWidthKSolution K Ψ ∧ (∀ v, 0 ≤ Ψ v) ∧ Ψ ⟨Xb, p⟩ = 1 ∧
        (∀ X g, ¬ orTractableIsRob H lam2 lam3 K X g → Ψ ⟨X, g⟩ = 0) := by
      rcases hprob with ⟨hL, hf, hR⟩ | ⟨hR, hf, hL⟩
      · let XL : {Z : Finset G.edgeSet // Z.card ≤ K} :=
          ⟨orLeftProj Xb.1, (card_orLeftProj_le Xb.1).trans Xb.2⟩
        obtain ⟨Φf, hΦf_p, hΦf_zero, hΦf_1⟩ := hfix2 XL _ hf
        have hΦf_w : @IsWidthKSolution _ G.edgeSet _ strB2 _ _ K Φf :=
          (isSolution_widthKSystem_iff K Φf).mp (isPSolution_iff.mp hΦf_p).1
        let Ψf : CSPVar Z2Z3OrLang B Z2Z3OrElem K → ℚ :=
          @orLiftSolLeft (CosetLang (Multiplicative (ZMod 2)) 3)
            (CosetLang (Multiplicative (ZMod 3)) 3) _
            (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) G.edgeSet G.edgeSet
            _ _ strB2 strB3 ∅ ∅ K Φf (fun _ ↦ .c2)
        have hΨf_l := @lem_hom_or_tractable_solution_left
          (CosetLang (Multiplicative (ZMod 2)) 3) (CosetLang (Multiplicative (ZMod 3)) 3) _ _
          (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) G.edgeSet G.edgeSet
          _ _ _ _ strB2 strB3 K Φf hΦf_w
        have hΨf_nn : ∀ v, 0 ≤ Ψf v := fun v ↦ by
          rcases hΨf_l.2.2 2 (isPSolution_iff.mp hΦf_p).2 v with h0 | ⟨z, hz⟩
          · dsimp only [Ψf]; rw [h0]
          · dsimp only [Ψf]; rw [hz]; positivity
        refine ⟨Ψf, hΨf_l.1, hΨf_nn, ?_, ?_⟩
        · dsimp only [Ψf]
          rw [@orLiftSolLeft_apply_pos _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φf (fun _ ↦ .c2)
            ⟨Xb, p⟩ hL hR]
          exact hΦf_1
        · intro X g hnot
          by_cases hcond :
              (∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
                ∃ a₁, g ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁) ∧
              (∀ b₂ (hb : b₂ ∈ orRightProj X.1), g ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .c2)
          · dsimp only [Ψf]
            rw [@orLiftSolLeft_apply_pos _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φf (fun _ ↦ .c2)
              ⟨X, g⟩ hcond.1 hcond.2]
            exact hΦf_zero ⟨orLeftProj X.1, (card_orLeftProj_le X.1).trans X.2⟩ _
              (fun hrob ↦ hnot (Or.inl ⟨hcond.1, hrob, hcond.2⟩))
          · exact @orLiftSolLeft_apply_neg _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φf (fun _ ↦ .c2)
              ⟨X, g⟩ hcond
      · let XR : {Z : Finset G.edgeSet // Z.card ≤ K} :=
          ⟨orRightProj Xb.1, (card_orRightProj_le Xb.1).trans Xb.2⟩
        obtain ⟨Φf, hΦf_p, hΦf_zero, hΦf_1⟩ := hfix3 XR _ hf
        have hΦf_w : @IsWidthKSolution _ G.edgeSet _ strB3 _ _ K Φf :=
          (isSolution_widthKSystem_iff K Φf).mp (isPSolution_iff.mp hΦf_p).1
        let Ψf : CSPVar Z2Z3OrLang B Z2Z3OrElem K → ℚ :=
          @orLiftSolRight (CosetLang (Multiplicative (ZMod 2)) 3)
            (CosetLang (Multiplicative (ZMod 3)) 3) _
            (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) G.edgeSet G.edgeSet
            _ _ strB2 strB3 ∅ ∅ K Φf (fun _ ↦ .c1)
        have hΨf_r := @lem_hom_or_tractable_solution_right
          (CosetLang (Multiplicative (ZMod 2)) 3) (CosetLang (Multiplicative (ZMod 3)) 3) _ _
          (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) G.edgeSet G.edgeSet
          _ _ _ _ strB2 strB3 K Φf hΦf_w
        have hΨf_nn : ∀ v, 0 ≤ Ψf v := fun v ↦ by
          rcases hΨf_r.2.2 3 (isPSolution_iff.mp hΦf_p).2 v with h0 | ⟨z, hz⟩
          · dsimp only [Ψf]; rw [h0]
          · dsimp only [Ψf]; rw [hz]; positivity
        refine ⟨Ψf, hΨf_r.1, hΨf_nn, ?_, ?_⟩
        · dsimp only [Ψf]
          rw [@orLiftSolRight_apply_pos _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φf (fun _ ↦ .c1)
            ⟨Xb, p⟩ hR hL]
          exact hΦf_1
        · intro X g hnot
          by_cases hcond :
              (∀ b₂ (hb : b₂ ∈ orRightProj X.1),
                ∃ a₂, g ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) ∧
              (∀ b₁ (hb : b₁ ∈ orLeftProj X.1), g ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .c1)
          · dsimp only [Ψf]
            rw [@orLiftSolRight_apply_pos _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φf (fun _ ↦ .c1)
              ⟨X, g⟩ hcond.1 hcond.2]
            exact hΦf_zero ⟨orRightProj X.1, (card_orRightProj_le X.1).trans X.2⟩ _
              (fun hrob ↦ hnot (Or.inr ⟨hcond.1, hrob, hcond.2⟩))
          · exact @orLiftSolRight_apply_neg _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φf
              (fun _ ↦ .c1) ⟨X, g⟩ hcond
    obtain ⟨Ψf, hΨf_w, hΨf_nn, hΨf_1, hΨf_supp⟩ := hlift_fix
    have hblp1 : IsBLPSolution 1 (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψf)) :=
      isBLPSolution_restrict (by omega : 1 ≤ K) (by omega)
        ((lem_cspiso_implies_aip harK hΨf_w).2.1 hΨf_nn)
    refine ⟨restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψf), hblp1, ?_, ?_⟩
    · change ipOfWidthK harK Ψf (.mu R b a) = 1
      rw [ipOfWidthK_mu_of_hom harK Ψf R b a p hp]
      exact hΨf_1
    · rw [clapZeroConstraint_iff]
      intro r' R' b' a' ha'
      change ipOfWidthK harK Ψf (.mu R' b' a') = 0
      by_cases hex : ∃ q : PartialHom Z2Z3OrLang (B := B) (A := Z2Z3OrElem)
          (Finset.univ.image b'.1),
          ∀ j, q ⟨b'.1 j, Finset.mem_image_of_mem b'.1 (Finset.mem_univ j)⟩ = a'.1 j
      · obtain ⟨q, hq⟩ := hex
        rw [ipOfWidthK_mu_of_hom harK Ψf R' b' a' q hq]
        exact hΨf_supp
          ⟨Finset.univ.image b'.1, Finset.card_image_le.trans (by simpa using harK ⟨R'⟩)⟩ q
          (fun hrob ↦ ha' ⟨q, hq, hrob⟩)
      · exact ipOfWidthK_mu_of_not_hom harK Ψf R' b' a' hex
  have hS_le : clapLe S_rob (clapFixedPoint Z2Z3OrLang B Z2Z3OrElem) :=
    clapLe_clapFixedPoint hS_stable
  have hne : CLAPNonempty Z2Z3OrLang Z2Z3OrElem B := by
    rw [clapNonempty_iff]
    intro r R b
    let Xb : Finset B := Finset.univ.image b.1
    have hXb : Xb.card ≤ K := Finset.card_image_le.trans (by simpa using harK ⟨R⟩)
    have hX1 : (orLeftProj Xb).card ≤ K := (card_orLeftProj_le Xb).trans hXb
    obtain ⟨f1_fun, hf1_rob⟩ := hrob2 (orLeftProj Xb) hX1
    let f1 := partialHomOfRobustlyConsistent H lam2 hcard3 hdeg_n f1_fun hf1_rob
    let p : PartialHom Z2Z3OrLang (B := B) (A := Z2Z3OrElem) Xb :=
      { toFun := fun x ↦
          match hx : x.1 with
          | .inl e => .inl (f1 ⟨e, mem_orLeftProj.mpr (hx ▸ x.2)⟩)
          | .inr _ => .c2
        map_rel' := fun {r'} R' t ht ↦ by
          cases R' with
          | left R₁ =>
            obtain ⟨u, hu, hru⟩ := ht
            left
            refine ⟨fun j ↦ f1 ⟨u j, mem_orLeftProj.mpr ?_⟩, funext fun j ↦ ?_, ?_⟩
            · have hj := congrFun hu j; dsimp only [Function.comp_apply] at hj
              rw [← hj]; exact (t j).2
            · have hj := congrFun hu j; dsimp only [Function.comp_apply] at hj ⊢
              split
              · rename_i e he; exact congrArg OrElem.inl (congrArg f1
                  (Subtype.ext (Sum.inl.inj (he.symm.trans hj))))
              · rename_i e he; exact False.elim (Sum.inr_ne_inl (he.symm.trans hj))
            · exact f1.map_rel R₁ (fun j ↦ ⟨u j, mem_orLeftProj.mpr (by
                have hj := congrFun hu j; dsimp only [Function.comp_apply] at hj
                rw [← hj]; exact (t j).2)⟩) hru
          | right R₂ =>
            obtain ⟨u, hu, _⟩ := ht
            right; left; intro j
            have hj := congrFun hu j; dsimp only [Function.comp_apply] at hj ⊢
            split
            · rename_i e he; exact False.elim (Sum.inl_ne_inr (he.symm.trans hj))
            · rfl
          | sep =>
            obtain ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := ht
            dsimp only at hb₁ hb₂
            left
            constructor
            · refine ⟨f1 ⟨b₁, mem_orLeftProj.mpr (hb₁ ▸ (t 0).2)⟩, ?_⟩
              dsimp only; split
              · rename_i e he; exact congrArg OrElem.inl (congrArg f1
                  (Subtype.ext (Sum.inl.inj (he.symm.trans hb₁))))
              · rename_i e he; exact False.elim (Sum.inr_ne_inl (he.symm.trans hb₁))
            · left; dsimp only; split
              · rename_i e he; exact False.elim (Sum.inl_ne_inr (he.symm.trans hb₂))
              · rfl }
    have hpL : ∀ e (he : e ∈ orLeftProj Xb),
        ∃ a₁, p ⟨Sum.inl e, mem_orLeftProj.mp he⟩ = .inl a₁ :=
      fun e he ↦ ⟨f1 ⟨e, he⟩, rfl⟩
    have hpR : ∀ e (he : e ∈ orRightProj Xb), p ⟨Sum.inr e, mem_orRightProj.mp he⟩ = .c2 :=
      fun _ _ ↦ rfl
    have hExt : (@orExtractLeft _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ _ p hpL :
        orLeftProj Xb → Multiplicative (ZMod 2)) = f1_fun := by
      funext ⟨e, he⟩
      apply OrElem.inl.inj (A₂ := Multiplicative (ZMod 3))
      rw [orExtractLeft_spec]
      change OrElem.inl (f1 ⟨e, he⟩) = OrElem.inl (f1_fun ⟨e, he⟩)
      exact congrArg OrElem.inl
        (congrFun (partialHomOfRobustlyConsistent_toFun H lam2 hcard3 hdeg_n f1_fun hf1_rob)
          ⟨e, he⟩)
    let a : {t : Fin r → Z2Z3OrElem // RelMap R t} :=
      ⟨fun j ↦ p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩,
        p.map_rel R (fun j ↦ ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩) b.2⟩
    exact ⟨a, (clapLe_iff.mp hS_le) R b ⟨p, fun _ ↦ rfl,
      Or.inl ⟨hpL, hExt ▸ hf1_rob, hpR⟩⟩⟩
  have hzero_avg : CLAPZeroConstraint (clapFixedPoint Z2Z3OrLang B Z2Z3OrElem)
      (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψ_avg)) := by
    rw [clapZeroConstraint_iff]
    intro r' R' b' a' ha'
    change ipOfWidthK harK Ψ_avg (.mu R' b' a') = 0
    by_cases hex : ∃ q : PartialHom Z2Z3OrLang (B := B) (A := Z2Z3OrElem)
        (Finset.univ.image b'.1),
        ∀ j, q ⟨b'.1 j, Finset.mem_image_of_mem b'.1 (Finset.mem_univ j)⟩ = a'.1 j
    · obtain ⟨q, hq⟩ := hex
      rw [ipOfWidthK_mu_of_hom harK Ψ_avg R' b' a' q hq]
      have hnot : ¬ orTractableIsRob H lam2 lam3 K
          ⟨Finset.univ.image b'.1, Finset.card_image_le.trans (by simpa using harK ⟨R'⟩)⟩ q :=
        fun hrob ↦ ha' ((clapLe_iff.mp hS_le) R' b' ⟨q, hq, hrob⟩)
      dsimp only [Ψ_avg]
      rw [hΨ2_supp _ _ hnot, hΨ3_supp _ _ hnot]; ring
    · exact ipOfWidthK_mu_of_not_hom harK Ψ_avg R' b' a' hex
  have hzero_Ξ : CLAPZeroConstraint (clapFixedPoint Z2Z3OrLang B Z2Z3OrElem)
      (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK ΞK)) := by
    rw [clapZeroConstraint_iff]
    intro r' R' b' a' ha'
    change ipOfWidthK harK ΞK (.mu R' b' a') = 0
    by_cases hex : ∃ q : PartialHom Z2Z3OrLang (B := B) (A := Z2Z3OrElem)
        (Finset.univ.image b'.1),
        ∀ j, q ⟨b'.1 j, Finset.mem_image_of_mem b'.1 (Finset.mem_univ j)⟩ = a'.1 j
    · obtain ⟨q, hq⟩ := hex
      rw [ipOfWidthK_mu_of_hom harK ΞK R' b' a' q hq]
      have hnot : ¬ orTractableIsRob H lam2 lam3 K
          ⟨Finset.univ.image b'.1, Finset.card_image_le.trans (by simpa using harK ⟨R'⟩)⟩ q :=
        fun hrob ↦ ha' ((clapLe_iff.mp hS_le) R' b' ⟨q, hq, hrob⟩)
      exact hΞK_supp
        ⟨Finset.univ.image b'.1, Finset.card_image_le.trans (by simpa using harK ⟨R'⟩)⟩ q hnot
    · exact ipOfWidthK_mu_of_not_hom harK ΞK R' b' a' hex
  have hBLP1 : IsBLPSolution 1 (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψ_avg)) :=
    isBLPSolution_restrict (by omega : 1 ≤ K) (by omega) hBLP_K
  have hAIP1 : IsAIPSolution 1 (restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK ΞK)) :=
    isAIPSolution_restrict (by omega : 1 ≤ K) (by omega) hAIP_K
  obtain ⟨Φ_rip, hΦ_rip⟩ := (exists_relativeInteriorPoint_iff
    (extra := CLAPZeroConstraint (clapFixedPoint Z2Z3OrLang B Z2Z3OrElem))
    (fun s w _ _ Ψ hΨ ↦ CLAPZeroConstraint.convex_sum _ s w Ψ (fun i hi ↦ (hΨ i hi).2))).mpr
    ⟨_, hBLP1, hzero_avg⟩
  rw [clapPrimeAccepts_iff, bakAcceptsWith_iff]
  refine ⟨hne, Φ_rip, hΦ_rip, restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK ΞK), hAIP1,
    hzero_Ξ, fun x hx ↦ ?_⟩
  have h0 : restrictIPVar (by omega : 1 ≤ K) (ipOfWidthK harK Ψ_avg) x = 0 := by
    by_contra hne0
    exact (((isRelativeInteriorPoint_iff.mp hΦ_rip).2.2 x).mp ⟨_, hBLP1, hzero_avg, hne0⟩) hx
  cases x with
  | lam X f => exact hsupp_IP_K (.lam ⟨X.1, X.2.trans (by omega : 1 ≤ K)⟩ f) h0
  | mu R b a => exact hsupp_IP_K (.mu R b a) h0

private theorem orTractable_accepts_core {V : Type} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G)
    (lam2 : V → Multiplicative (ZMod 2)) (lam3 : V → Multiplicative (ZMod 3))
    (K kn : ℕ) (hK3 : 3 ≤ K) (hkn : kn ≤ K) (hcard3 : 3 ≤ Fintype.card V)
    (hdeg_n : let _ := Classical.decRel G.Adj; ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    (Φ2 :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ := tseitinStruct H lam2
      CSPVar (CosetLang (Multiplicative (ZMod 2)) 3) G.edgeSet (Multiplicative (ZMod 2)) K → ℚ)
    (hΦ2_p :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ := tseitinStruct H lam2
      IsPSolution 2 (widthKSystem (CosetLang (Multiplicative (ZMod 2)) 3)
        G.edgeSet (Multiplicative (ZMod 2)) K) Φ2)
    (hΦ2_zero :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ := tseitinStruct H lam2
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 2)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 2)) X.1),
        ¬ IsRobustlyConsistent H lam2 f → Φ2 ⟨X, f⟩ = 0)
    (hΦ2_pos :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ := tseitinStruct H lam2
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 2)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 2)) X.1),
        IsRobustlyConsistent H lam2 f → ∃ ℓ : ℕ, Φ2 ⟨X, f⟩ = 1 / (2 : ℚ) ^ ℓ)
    (Φ3 :
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ := tseitinStruct H lam3
      CSPVar (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet (Multiplicative (ZMod 3)) K → ℚ)
    (hΦ3_p :
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ := tseitinStruct H lam3
      IsPSolution 3 (widthKSystem (CosetLang (Multiplicative (ZMod 3)) 3)
        G.edgeSet (Multiplicative (ZMod 3)) K) Φ3)
    (hΦ3_zero :
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ := tseitinStruct H lam3
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 3)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 3)) X.1),
        ¬ IsRobustlyConsistent H lam3 f → Φ3 ⟨X, f⟩ = 0)
    (hΦ3_pos :
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ := tseitinStruct H lam3
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 3)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 3)) X.1),
        IsRobustlyConsistent H lam3 f → ∃ ℓ : ℕ, Φ3 ⟨X, f⟩ = 1 / (3 : ℚ) ^ ℓ)
    (hkc2 :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ := tseitinStruct H lam2
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 2)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 2)) X.1),
        IsRobustlyConsistent H lam2 f →
        f ∈ kConsistency (CosetLang (Multiplicative (ZMod 2)) 3)
          G.edgeSet (Multiplicative (ZMod 2)) K X)
    (hkc3 :
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ := tseitinStruct H lam3
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 3)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 3)) X.1),
        IsRobustlyConsistent H lam3 f →
        f ∈ kConsistency (CosetLang (Multiplicative (ZMod 3)) 3)
          G.edgeSet (Multiplicative (ZMod 3)) K X)
    (hrob2 : ∀ X : Finset G.edgeSet, X.card ≤ K →
      ∃ f : X → Multiplicative (ZMod 2), IsRobustlyConsistent H lam2 f)
    (hfix2 :
      let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
        cosetTemplate (Multiplicative (ZMod 2)) 3
      let _ := tseitinStruct H lam2
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 2)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 2)) X.1),
        IsRobustlyConsistent H lam2 f →
        ∃ Φ : CSPVar (CosetLang (Multiplicative (ZMod 2)) 3) G.edgeSet
            (Multiplicative (ZMod 2)) K → ℚ,
          IsPSolution 2 (widthKSystem (CosetLang (Multiplicative (ZMod 2)) 3)
            G.edgeSet (Multiplicative (ZMod 2)) K) Φ ∧
          (∀ (Y : {Z : Finset G.edgeSet // Z.card ≤ K})
            (g : PartialHom (CosetLang (Multiplicative (ZMod 2)) 3)
              (B := G.edgeSet) (A := Multiplicative (ZMod 2)) Y.1),
            ¬ IsRobustlyConsistent H lam2 g → Φ ⟨Y, g⟩ = 0) ∧
          Φ ⟨X, f⟩ = 1)
    (hfix3 :
      let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
        cosetTemplate (Multiplicative (ZMod 3)) 3
      let _ := tseitinStruct H lam3
      ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ K})
        (f : PartialHom (CosetLang (Multiplicative (ZMod 3)) 3)
          (B := G.edgeSet) (A := Multiplicative (ZMod 3)) X.1),
        IsRobustlyConsistent H lam3 f →
        ∃ Φ : CSPVar (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet
            (Multiplicative (ZMod 3)) K → ℚ,
          IsPSolution 3 (widthKSystem (CosetLang (Multiplicative (ZMod 3)) 3)
            G.edgeSet (Multiplicative (ZMod 3)) K) Φ ∧
          (∀ (Y : {Z : Finset G.edgeSet // Z.card ≤ K})
            (g : PartialHom (CosetLang (Multiplicative (ZMod 3)) 3)
              (B := G.edgeSet) (A := Multiplicative (ZMod 3)) Y.1),
            ¬ IsRobustlyConsistent H lam3 g → Φ ⟨Y, g⟩ = 0) ∧
          Φ ⟨X, f⟩ = 1) :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
    let _ : Z2Z3OrLang.Structure (G.edgeSet ⊕ G.edgeSet) :=
      @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
        (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet G.edgeSet
        (tseitinStruct H lam2) (tseitinStruct H lam3)
    ZAffineAccepts Z2Z3OrLang Z2Z3OrElem (G.edgeSet ⊕ G.edgeSet) kn ∧
    BAkAccepts Z2Z3OrLang Z2Z3OrElem (G.edgeSet ⊕ G.edgeSet) 1 ∧
    BAkAccepts Z2Z3OrLang Z2Z3OrElem (G.edgeSet ⊕ G.edgeSet) kn ∧
    CLAPPrimeAccepts Z2Z3OrLang Z2Z3OrElem (G.edgeSet ⊕ G.edgeSet) := by
  classical
  dsimp only
  let _ := z2Coset; let _ := z3Coset
  let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
  let _ := finZ2Rels; let _ := finZ3Rels
  let _ : Finite (Σ r, Z2Z3OrLang.Relations r) := finite_orLang_rels
  let strB2 : (CosetLang (Multiplicative (ZMod 2)) 3).Structure G.edgeSet := tseitinStruct H lam2
  let strB3 : (CosetLang (Multiplicative (ZMod 3)) 3).Structure G.edgeSet := tseitinStruct H lam3
  let B : Type := G.edgeSet ⊕ G.edgeSet
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype B := inferInstance
  let strB : Z2Z3OrLang.Structure B :=
    @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
      (CosetLang (Multiplicative (ZMod 3)) 3) G.edgeSet G.edgeSet strB2 strB3
  let _ := strB2; let _ := strB3; let _ := strB
  have hΦ2_w : @IsWidthKSolution _ G.edgeSet _ strB2 _ _ K Φ2 :=
    (isSolution_widthKSystem_iff K Φ2).mp (isPSolution_iff.mp hΦ2_p).1
  have hΦ3_w : @IsWidthKSolution _ G.edgeSet _ strB3 _ _ K Φ3 :=
    (isSolution_widthKSystem_iff K Φ3).mp (isPSolution_iff.mp hΦ3_p).1
  let Ψ2 : CSPVar Z2Z3OrLang B Z2Z3OrElem K → ℚ :=
    @orLiftSolLeft (CosetLang (Multiplicative (ZMod 2)) 3)
      (CosetLang (Multiplicative (ZMod 3)) 3) _
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) G.edgeSet G.edgeSet
      _ _ strB2 strB3 ∅ ∅ K Φ2 (fun _ ↦ .c2)
  let Ψ3 : CSPVar Z2Z3OrLang B Z2Z3OrElem K → ℚ :=
    @orLiftSolRight (CosetLang (Multiplicative (ZMod 2)) 3)
      (CosetLang (Multiplicative (ZMod 3)) 3) _
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) G.edgeSet G.edgeSet
      _ _ strB2 strB3 ∅ ∅ K Φ3 (fun _ ↦ .c1)
  have hΨ2_lift := @lem_hom_or_tractable_solution_left
    (CosetLang (Multiplicative (ZMod 2)) 3) (CosetLang (Multiplicative (ZMod 3)) 3) _ _
    (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) G.edgeSet G.edgeSet
    _ _ _ _ strB2 strB3 K Φ2 hΦ2_w
  have hΨ3_lift := @lem_hom_or_tractable_solution_right
    (CosetLang (Multiplicative (ZMod 2)) 3) (CosetLang (Multiplicative (ZMod 3)) 3) _ _
    (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) G.edgeSet G.edgeSet
    _ _ _ _ strB2 strB3 K Φ3 hΦ3_w
  have hΨ2_p : IsPSolution 2 (widthKSystem Z2Z3OrLang B Z2Z3OrElem K) Ψ2 :=
    isPSolution_iff.mpr ⟨(isSolution_widthKSystem_iff K Ψ2).mpr hΨ2_lift.1,
      hΨ2_lift.2.2 2 (isPSolution_iff.mp hΦ2_p).2⟩
  have hΨ3_p : IsPSolution 3 (widthKSystem Z2Z3OrLang B Z2Z3OrElem K) Ψ3 :=
    isPSolution_iff.mpr ⟨(isSolution_widthKSystem_iff K Ψ3).mpr hΨ3_lift.1,
      hΨ3_lift.2.2 3 (isPSolution_iff.mp hΦ3_p).2⟩
  have hΨ2_supp : ∀ X g, ¬ orTractableIsRob H lam2 lam3 K X g → Ψ2 ⟨X, g⟩ = 0 := by
    intro X g hnot
    by_cases hcond :
        (∀ b₁ (hb : b₁ ∈ orLeftProj X.1), ∃ a₁, g ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁) ∧
        (∀ b₂ (hb : b₂ ∈ orRightProj X.1), g ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .c2)
    · dsimp only [Ψ2]
      rw [@orLiftSolLeft_apply_pos _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φ2 (fun _ ↦ .c2)
        ⟨X, g⟩ hcond.1 hcond.2]
      exact hΦ2_zero ⟨orLeftProj X.1, (card_orLeftProj_le X.1).trans X.2⟩ _
        (fun hrob ↦ hnot (Or.inl ⟨hcond.1, hrob, hcond.2⟩))
    · exact @orLiftSolLeft_apply_neg _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φ2 (fun _ ↦ .c2)
        ⟨X, g⟩ hcond
  have hΨ3_supp : ∀ X g, ¬ orTractableIsRob H lam2 lam3 K X g → Ψ3 ⟨X, g⟩ = 0 := by
    intro X g hnot
    by_cases hcond :
        (∀ b₂ (hb : b₂ ∈ orRightProj X.1), ∃ a₂, g ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) ∧
        (∀ b₁ (hb : b₁ ∈ orLeftProj X.1), g ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .c1)
    · dsimp only [Ψ3]
      rw [@orLiftSolRight_apply_pos _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φ3 (fun _ ↦ .c1)
        ⟨X, g⟩ hcond.1 hcond.2]
      exact hΦ3_zero ⟨orRightProj X.1, (card_orRightProj_le X.1).trans X.2⟩ _
        (fun hrob ↦ hnot (Or.inr ⟨hcond.1, hrob, hcond.2⟩))
    · exact @orLiftSolRight_apply_neg _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φ3 (fun _ ↦ .c1)
        ⟨X, g⟩ hcond
  have hΨ2_nn : ∀ v, 0 ≤ Ψ2 v := fun v ↦ by
    rcases (isPSolution_iff.mp hΨ2_p).2 v with h0 | ⟨z, hz⟩
    · rw [h0]
    · rw [hz]; positivity
  have hΨ3_nn : ∀ v, 0 ≤ Ψ3 v := fun v ↦ by
    rcases (isPSolution_iff.mp hΨ3_p).2 v with h0 | ⟨z, hz⟩
    · rw [h0]
    · rw [hz]; positivity
  have havg_pos : ∀ X g, orTractableIsRob H lam2 lam3 K X g →
      0 < (1 / 2 : ℚ) * Ψ2 ⟨X, g⟩ + (1 / 2 : ℚ) * Ψ3 ⟨X, g⟩ := by
    intro X g hrob
    rcases hrob with ⟨hL, hf, hR⟩ | ⟨hR, hf, hL⟩
    · have h2 : 0 < Ψ2 ⟨X, g⟩ := by
        dsimp only [Ψ2]
        rw [@orLiftSolLeft_apply_pos _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φ2 (fun _ ↦ .c2)
          ⟨X, g⟩ hL hR]
        obtain ⟨ℓ, hℓ⟩ := hΦ2_pos ⟨orLeftProj X.1, (card_orLeftProj_le X.1).trans X.2⟩ _ hf
        rw [hℓ]; positivity
      have h3 : 0 ≤ Ψ3 ⟨X, g⟩ := hΨ3_nn ⟨X, g⟩
      linarith
    · have h3 : 0 < Ψ3 ⟨X, g⟩ := by
        dsimp only [Ψ3]
        rw [@orLiftSolRight_apply_pos _ _ _ _ _ _ _ _ _ strB2 strB3 ∅ ∅ K Φ3 (fun _ ↦ .c1)
          ⟨X, g⟩ hR hL]
        obtain ⟨ℓ, hℓ⟩ := hΦ3_pos ⟨orRightProj X.1, (card_orRightProj_le X.1).trans X.2⟩ _ hf
        rw [hℓ]; positivity
      have h2 : 0 ≤ Ψ2 ⟨X, g⟩ := hΨ2_nn ⟨X, g⟩
      linarith
  obtain ⟨ΞK, hΞK_int_sol, hΞK_zero⟩ := lem_p_q_solution_implies_integral
    (by decide : Nat.Coprime 2 3) hΨ2_p hΨ3_p
  obtain ⟨hΞK_sol, hΞK_int⟩ := isIntegralSolution_iff.mp hΞK_int_sol
  have hΞK_w : IsWidthKSolution K ΞK := (isSolution_widthKSystem_iff K ΞK).mp hΞK_sol
  have hΞK_supp : ∀ X g, ¬ orTractableIsRob H lam2 lam3 K X g → ΞK ⟨X, g⟩ = 0 := fun X g hnot ↦
    hΞK_zero ⟨X, g⟩ (hΨ2_supp X g hnot) (hΨ3_supp X g hnot)
  let Ψ_avg : CSPVar Z2Z3OrLang B Z2Z3OrElem K → ℚ :=
    fun v ↦ (1 / 2 : ℚ) * Ψ2 v + (1 / 2 : ℚ) * Ψ3 v
  have hΨ_avg_w : IsWidthKSolution K Ψ_avg :=
    (isSolution_widthKSystem_iff K Ψ_avg).mp
      ((isPSolution_iff.mp hΨ2_p).1.affine_comb (isPSolution_iff.mp hΨ3_p).1 (by norm_num))
  have hΨ_avg_nn : ∀ v, 0 ≤ Ψ_avg v := fun v ↦ by
    have h2 := hΨ2_nn v; have h3 := hΨ3_nn v; dsimp only [Ψ_avg]; linarith
  have hrob_kc : ∀ X g, orTractableIsRob H lam2 lam3 K X g →
      g ∈ kConsistency Z2Z3OrLang B Z2Z3OrElem K X := by
    intro X g hrob
    rcases hrob with ⟨hL, hf, hR⟩ | ⟨hR, hf, hL⟩
    · exact @lem_hom_or_tractable_k_consistency_left _ _ _ _ _ _ _ _ _ _ strB2 strB3 K X g hL
        (hkc2 ⟨orLeftProj X.1, (card_orLeftProj_le X.1).trans X.2⟩ _ hf) hR
    · exact @lem_hom_or_tractable_k_consistency_right _ _ _ _ _ _ _ _ _ _ strB2 strB3 K X g hR
        (hkc3 ⟨orRightProj X.1, (card_orRightProj_le X.1).trans X.2⟩ _ hf) hL
  have harK : ∀ {r : ℕ}, Nonempty (Z2Z3OrLang.Relations r) → r ≤ K :=
    fun h ↦ (arity_z2z3OrLang_le h).trans hK3
  have hBLP_K : IsBLPSolution K (ipOfWidthK harK Ψ_avg) :=
    (lem_cspiso_implies_aip harK hΨ_avg_w).2.1 hΨ_avg_nn
  have hAIP_K : IsAIPSolution K (ipOfWidthK harK ΞK) :=
    (lem_cspiso_implies_aip harK hΞK_w).2.2 hΞK_int
  have hsupp_IP_K : ∀ x : IPVar Z2Z3OrLang B Z2Z3OrElem K,
      ipOfWidthK harK Ψ_avg x = 0 → ipOfWidthK harK ΞK x = 0 := by
    intro x hx
    cases x with
    | lam X f =>
      by_cases hp : ∃ p : PartialHom Z2Z3OrLang (B := B) (A := Z2Z3OrElem) X.1,
          (p : X.1 → Z2Z3OrElem) = f
      · obtain ⟨p, rfl⟩ := hp
        rw [ipOfWidthK_lam_of_hom] at hx ⊢
        exact hΞK_supp X p (fun hrob ↦ ne_of_gt (havg_pos X p hrob) hx)
      · exact ipOfWidthK_lam_of_not_hom harK ΞK X f hp
    | mu R b a =>
      let _ : DecidableEq B := Classical.decEq B
      by_cases hp : ∃ p : PartialHom Z2Z3OrLang (B := B) (A := Z2Z3OrElem) (Finset.univ.image b.1),
          ∀ j, p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩ = a.1 j
      · obtain ⟨p, hp⟩ := hp
        rw [ipOfWidthK_mu_of_hom harK Ψ_avg R b a p hp] at hx
        rw [ipOfWidthK_mu_of_hom harK ΞK R b a p hp]
        exact hΞK_supp
          ⟨Finset.univ.image b.1, Finset.card_image_le.trans (by simpa using harK ⟨R⟩)⟩ p
          (fun hrob ↦ ne_of_gt
            (havg_pos ⟨Finset.univ.image b.1,
              Finset.card_image_le.trans (by simpa using harK ⟨R⟩)⟩ p hrob) hx)
      · exact ipOfWidthK_mu_of_not_hom harK ΞK R b a hp
  have hBA_m : ∀ {m : ℕ} (hm : m ≤ K), BAkAccepts Z2Z3OrLang Z2Z3OrElem B m := by
    intro m hm
    have hBLP_m : IsBLPSolution m (restrictIPVar hm (ipOfWidthK harK Ψ_avg)) :=
      isBLPSolution_restrict hm (by omega) hBLP_K
    have hAIP_m : IsAIPSolution m (restrictIPVar hm (ipOfWidthK harK ΞK)) :=
      isAIPSolution_restrict hm (by omega) hAIP_K
    obtain ⟨Φ_rip, hΦ_rip⟩ := (exists_relativeInteriorPoint_iff
      (extra := fun _ : IPVar Z2Z3OrLang B Z2Z3OrElem m → ℚ ↦ True)
      (fun _ _ _ _ _ _ ↦ trivial)).mpr ⟨_, hBLP_m, trivial⟩
    rw [bakAccepts_iff, bakAcceptsWith_iff]
    refine ⟨Φ_rip, hΦ_rip, restrictIPVar hm (ipOfWidthK harK ΞK), hAIP_m, trivial, fun x hx ↦ ?_⟩
    have h0 : restrictIPVar hm (ipOfWidthK harK Ψ_avg) x = 0 := by
      by_contra hne
      exact (((isRelativeInteriorPoint_iff.mp hΦ_rip).2.2 x).mp ⟨_, hBLP_m, trivial, hne⟩) hx
    cases x with
    | lam X f => exact hsupp_IP_K (.lam ⟨X.1, X.2.trans hm⟩ f) h0
    | mu R b a => exact hsupp_IP_K (.mu R b a) h0
  refine ⟨?_, hBA_m (by omega), hBA_m hkn, ?_⟩
  · rw [zAffineAccepts_iff]
    let Ξk : CSPVar Z2Z3OrLang B Z2Z3OrElem kn → ℚ :=
      fun ⟨X, g⟩ ↦ ΞK ⟨⟨X.1, X.2.trans hkn⟩, g⟩
    have hΞk_w : IsWidthKSolution kn Ξk := by
      rw [isWidthKSolution_iff]
      refine ⟨fun X hX x hx g ↦
        (isWidthKSolution_iff.mp hΞK_w).1 X (hX.trans hkn) x hx g,
        (isWidthKSolution_iff.mp hΞK_w).2⟩
    have hΞk_supp : ∀ (X : {Z : Finset B // Z.card ≤ kn}) g,
        g ∉ kConsistency Z2Z3OrLang B Z2Z3OrElem kn X → Ξk ⟨X, g⟩ = 0 := by
      intro X g hg
      have hkc_le : ∀ (Y : {Z : Finset B // Z.card ≤ kn}),
          kConsistency Z2Z3OrLang B Z2Z3OrElem K ⟨Y.1, Y.2.trans hkn⟩ ⊆
          kConsistency Z2Z3OrLang B Z2Z3OrElem kn Y := by
        let κ' : KConsistencyFamily Z2Z3OrLang B Z2Z3OrElem kn :=
          fun Y ↦ kConsistency Z2Z3OrLang B Z2Z3OrElem K ⟨Y.1, Y.2.trans hkn⟩
        have hκ' : IsKConsistent κ' := by
          obtain ⟨hforth, hdown⟩ := isKConsistent_iff.mp
            (isKConsistent_kConsistency Z2Z3OrLang B Z2Z3OrElem K)
          exact isKConsistent_iff.mpr
            ⟨fun X₁ Y₁ hYX f hf ↦ hforth ⟨X₁.1, X₁.2.trans hkn⟩ ⟨Y₁.1, Y₁.2.trans hkn⟩
              hYX f hf,
             fun X₁ Y₁ hYX f hf ↦ hdown ⟨X₁.1, X₁.2.trans hkn⟩ ⟨Y₁.1, Y₁.2.trans hkn⟩
              hYX f hf⟩
        exact fun Y ↦ le_kConsistency_of_isKConsistent hκ' Y
      exact hΞK_supp ⟨X.1, X.2.trans hkn⟩ g
        (fun hrob ↦ hg (hkc_le X (hrob_kc ⟨X.1, X.2.trans hkn⟩ g hrob)))
    obtain ⟨z, hz, _⟩ := isZAffineSolution_of_widthKSolution hΞk_w
      (fun v ↦ hΞK_int ⟨⟨v.1.1, v.1.2.trans hkn⟩, v.2⟩) hΞk_supp
    exact ⟨z, hz⟩
  · exact orTractable_clap_accepts H lam2 lam3 K hK3 hcard3 hdeg_n Ψ2 Ψ3 ΞK
      hΨ2_supp hΨ3_supp hΞK_supp hBLP_K hAIP_K hsupp_IP_K hrob2 hfix2 hfix3

private theorem orTractable_Z2_Z3_counterexample (k : ℕ → ℕ) (hk : IsSublinear k) :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
    ¬ ZAffineSolves Z2Z3OrLang Z2Z3OrElem k ∧
    ¬ BLPAIPSolves Z2Z3OrLang Z2Z3OrElem ∧
    ¬ BAkSolves Z2Z3OrLang Z2Z3OrElem k ∧
    ¬ CLAPSolves Z2Z3OrLang Z2Z3OrElem := by
  dsimp only
  let _ := z2Coset; let _ := z3Coset
  let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
  let _ := finZ2Rels; let _ := finZ3Rels
  let _ : Finite (Σ r, Z2Z3OrLang.Relations r) := finite_orLang_rels
  obtain ⟨V, instFV, G, hreg, h2conn, hexp, c₁, c₂, hc₁, _, hcardV⟩ := lem_existenceOfExpanders
  have hdeg3 : HasBoundedDegree G 3 := hasBoundedDegree_iff.mpr fun n v ↦ le_of_eq (hreg n v)
  obtain ⟨c, hc_fam⟩ := lem_expanderKeyProperty G h2conn hdeg3 hexp
  have hwc : IsWeaklyCClosedFamily G c := by
    obtain ⟨hc0, h2c, hcl⟩ := isCClosedFamily_iff.mp hc_fam
    exact isWeaklyCClosedFamily_iff.mpr ⟨hc0, h2c, fun _ ↦ 0,
      (isSublinear_iff (fun _ ↦ 0)).mpr fun ε hε ↦ ⟨0, fun n _ ↦ by
        simpa using mul_nonneg hε.le (Nat.cast_nonneg n)⟩,
      fun n ↦ by simpa using hcl n⟩
  have hgrow : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 := (hcardV n).1
    nlinarith
  let k_ext : ℕ → ℕ := fun m ↦ max 3 (1 * (Finset.range (2 * m + 1)).sup k)
  have hk_ext : IsSublinear k_ext := isSublinear_sup_scale hk 1 2 3
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; decide)
  have hp3 : IsPGroup 3 (Multiplicative (ZMod 3)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; decide)
  obtain ⟨N_rob2, hN_rob2⟩ := lem_robustly_consistent_for_all_small_contexts hwc hdeg3 hgrow hk_ext
    (Multiplicative (ZMod 2))
  obtain ⟨N_kc2, hN_kc2⟩ := lem_robustlyConsistentSurviveKconsistency hwc hdeg3 hgrow hk_ext
    (Multiplicative (ZMod 2))
  obtain ⟨N_kc3, hN_kc3⟩ := lem_robustlyConsistentSurviveKconsistency hwc hdeg3 hgrow hk_ext
    (Multiplicative (ZMod 3))
  obtain ⟨N_p2, hN_p2⟩ := lem_group_csp_p_solution hwc hdeg3 hgrow hk_ext (p := 2)
    (Multiplicative (ZMod 2)) hp2
  obtain ⟨N_p3, hN_p3⟩ := lem_group_csp_p_solution hwc hdeg3 hgrow hk_ext (p := 3)
    (Multiplicative (ZMod 3)) hp3
  obtain ⟨N_fix2, hN_fix2⟩ := cor_group_csp_p_solution_with_fixed_assignment hc_fam hdeg3 hgrow
    hk_ext (p := 2) (Multiplicative (ZMod 2)) hp2
  obtain ⟨N_fix3, hN_fix3⟩ := cor_group_csp_p_solution_with_fixed_assignment hc_fam hdeg3 hgrow
    hk_ext (p := 3) (Multiplicative (ZMod 3)) hp3
  obtain ⟨n, hn_rob2, hn_kc2, hn_kc3, hn_p2, hn_p3, hn_fix2, hn_fix3⟩ :
      ∃ n, N_rob2 ≤ n ∧ N_kc2 ≤ n ∧ N_kc3 ≤ n ∧
        N_p2 ≤ n ∧ N_p3 ≤ n ∧ N_fix2 ≤ n ∧ N_fix3 ≤ n :=
    ⟨max (max (max N_rob2 N_kc2) N_kc3) (max (max N_p2 N_p3) (max N_fix2 N_fix3)),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hVne : Nonempty (V n) := Fintype.card_pos_iff.mp (by have := (hcardV n).1; nlinarith)
  let _ : DecidableEq (V n) := Classical.decEq (V n)
  let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
  let v₀ : V n := Classical.arbitrary (V n)
  obtain ⟨H⟩ := exists_graphOrientation (G n)
  let lam2 : V n → Multiplicative (ZMod 2) :=
    fun v ↦ if v = v₀ then Multiplicative.ofAdd 1 else 1
  let lam3 : V n → Multiplicative (ZMod 3) :=
    fun v ↦ if v = v₀ then Multiplicative.ofAdd 1 else 1
  let strB2 : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (G n).edgeSet :=
    tseitinStruct H lam2
  let strB3 : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (G n).edgeSet :=
    tseitinStruct H lam3
  let B : Type := (G n).edgeSet ⊕ (G n).edgeSet
  let strB : Z2Z3OrLang.Structure B :=
    @orInstanceStruct (CosetLang (Multiplicative (ZMod 2)) 3)
      (CosetLang (Multiplicative (ZMod 3)) 3) (G n).edgeSet (G n).edgeSet strB2 strB3
  have hdeg_n : ∀ v : V n, 1 ≤ (G n).degree v ∧ (G n).degree v ≤ 3 := fun v ↦
    ⟨by rw [hreg n v]; omega, le_of_eq (hreg n v)⟩
  have hconn_n : (G n).Connected :=
    (SimpleGraph.isVertexConnected_iff.mp (h2conn n)).2 (s := ∅) (by simp) |> fun hc0 ↦
      ⟨fun u w ↦ by
        obtain ⟨p⟩ := hc0 ⟨u, by simp⟩ ⟨w, by simp⟩
        exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩⟩
  have hnotB2 : ¬ (let _ := strB2
      InCSP (CosetLang (Multiplicative (ZMod 2)) 3) (Multiplicative (ZMod 2)) (G n).edgeSet) := by
    have ht2 := tseitin_inCSP_iff H lam2 hconn_n hdeg_n
    dsimp only at ht2
    rw [ht2]
    have hprod : ∏ v : V n, lam2 v = Multiplicative.ofAdd (1 : ZMod 2) := by
      rw [Finset.prod_eq_single v₀]
      · simp [lam2]
      · intro v _ hv; simp [lam2, hv]
      · intro h; exact absurd (Finset.mem_univ v₀) h
    rw [hprod]
    intro h
    exact absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hnotB3 : ¬ (let _ := strB3
      InCSP (CosetLang (Multiplicative (ZMod 3)) 3) (Multiplicative (ZMod 3)) (G n).edgeSet) := by
    have ht3 := tseitin_inCSP_iff H lam3 hconn_n hdeg_n
    dsimp only at ht3
    rw [ht3]
    have hprod : ∏ v : V n, lam3 v = Multiplicative.ofAdd (1 : ZMod 3) := by
      rw [Finset.prod_eq_single v₀]
      · simp [lam3]
      · intro v _ hv; simp [lam3, hv]
      · intro h; exact absurd (Finset.mem_univ v₀) h
    rw [hprod]
    intro h
    exact absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hEne : Nonempty (G n).edgeSet := by
    have hdeg0 : 0 < (G n).degree v₀ := by rw [hreg n v₀]; omega
    have hpos : 0 < ((G n).neighborFinset v₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg0
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨s(v₀, w), (SimpleGraph.mem_neighborFinset (G n) v₀ w).mp hw⟩⟩
  have hnotB : ¬ (let _ := strB; InCSP Z2Z3OrLang Z2Z3OrElem B) := by
    let _ := strB2; let _ := strB3
    have hor := @lem_hom_or_construction_correct
      (CosetLang (Multiplicative (ZMod 2)) 3) (CosetLang (Multiplicative (ZMod 3)) 3)
      inferInstance inferInstance inferInstance inferInstance
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) (G n).edgeSet (G n).edgeSet
      inferInstance inferInstance strB2 strB3 hEne hEne ∅ ∅
    dsimp only at hor
    intro h
    rcases hor.mp h with h2 | h3
    · exact hnotB2 h2
    · exact hnotB3 h3
  have hK3 : 3 ≤ k_ext (G n).edgeFinset.card := le_max_left 3 _
  have hcardB : Fintype.card B = 2 * (G n).edgeFinset.card := by
    rw [Fintype.card_sum]
    have hEcard : Fintype.card (G n).edgeSet = (G n).edgeFinset.card := by
      rw [← Set.toFinset_card]
      exact congrArg Finset.card (by ext e; simp [SimpleGraph.mem_edgeFinset])
    omega
  have hk_le_K : k (Fintype.card B) ≤ k_ext (G n).edgeFinset.card := by
    rw [hcardB]
    have hmem : 2 * (G n).edgeFinset.card ∈ Finset.range (2 * (G n).edgeFinset.card + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hle := Finset.le_sup (f := k) hmem
    exact le_trans (by simpa using hle) (le_max_right 3 _)
  have hcard3 : 3 ≤ Fintype.card (V n) := by
    have := (SimpleGraph.isVertexConnected_iff.mp (h2conn n)).1
    rw [ENat.card_eq_coe_fintype_card] at this; exact_mod_cast this
  obtain ⟨Φ2, hΦ2_p, hΦ2_zero, hΦ2_pos⟩ := hN_p2 n hn_p2 H lam2
  obtain ⟨Φ3, hΦ3_p, hΦ3_zero, hΦ3_pos⟩ := hN_p3 n hn_p3 H lam3
  let _ := strB
  have hacc := orTractable_accepts_core H lam2 lam3 (k_ext (G n).edgeFinset.card)
    (k (Fintype.card B)) hK3 hk_le_K hcard3 hdeg_n
    Φ2 hΦ2_p hΦ2_zero hΦ2_pos Φ3 hΦ3_p hΦ3_zero hΦ3_pos
    (hN_kc2 n hn_kc2 H lam2) (hN_kc3 n hn_kc3 H lam3) (hN_rob2 n hn_rob2 H lam2)
    (fun Z f hf ↦ let ⟨Φ, h1, h2, h3, _⟩ := hN_fix2 n hn_fix2 H lam2 Z f hf; ⟨Φ, h1, h2, h3⟩)
    (fun Z f hf ↦ let ⟨Φ, h1, h2, h3, _⟩ := hN_fix3 n hn_fix3 H lam3 Z f hf; ⟨Φ, h1, h2, h3⟩)
  dsimp only at hacc
  exact ⟨fun hsol ↦ hnotB ((zAffineSolves_iff.mp hsol B).mp hacc.1),
    fun hsol ↦ hnotB ((blpAIPSolves_iff.mp hsol B).mp hacc.2.1),
    fun hsol ↦ hnotB ((bakSolves_iff.mp hsol B).mp hacc.2.2.1),
    fun hsol ↦ by
      rw [lem_clap_iff_weak] at hsol
      exact hnotB ((clapPrimeSolves_iff.mp hsol B).mp hacc.2.2.2)⟩

/-! ### Theorems 5.2, 5.5, 5.7, Refutation of Conjecture 5.1, and Theorem 1.1 -/

/-- **Theorem 5.2 (`thm:z-affine-does-not-solve-bounded-color-class`)**: For every sublinear
function `k ∈ o(n)` (and in particular every constant `k`), `ℤ`-affine `k`-consistency does not
solve `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])`. -/
theorem thm_z_affine_does_not_solve_bounded_color_class (k : ℕ → ℕ) (hk : IsSublinear k) :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
    ¬ ZAffineSolves Z2Z3OrLang Z2Z3OrElem k :=
  (orTractable_Z2_Z3_counterexample k hk).1

/-- **Unconditional Refutation of Conjecture 5.1 (`con:s3-or-Z`, Dalmau–Opršal [2024])**:
`OR_T[ℤ_2^[3], ℤ_3^[3]]` is a finite relational structure over a finite signature to which
`ThreeColorable` (`CSP(K_3)`) is not Datalog$^\cup$-reducible (Lemma 5.3), yet whose CSP is not
Datalog$^\cup$-reducible to `CSP(ℤ)` (by Dalmau–Opršal soundness and Theorem 5.2). -/
theorem not_dalmauOprsalConjecture : ¬ DalmauOprsalConjecture := by
  let _ := z2Coset; let _ := z3Coset
  let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
  let _ := finZ2Rels; let _ := finZ3Rels
  let _ : Finite (Σ r, Z2Z3OrLang.Relations r) := finite_orLang_rels
  intro hconj
  rcases dalmauOprsalConjecture_iff.mp hconj Z2Z3OrLang Z2Z3OrElem with h3col | hZ
  · exact lem_not_datalog_reducible h3col
  · obtain ⟨k, _, hk_solves⟩ := zAffineSolves_of_datalogUnionReduces_Z Z2Z3OrElem hZ
    exact thm_z_affine_does_not_solve_bounded_color_class (fun _ ↦ k) (isSublinear_const k)
      hk_solves

/-- **Theorem 5.5 (`thm:BLP-does-not-solve-bounded-color-class`)**: For every sublinear function
`k ∈ o(n)` (and in particular every constant `k`, including `BLP+AIP = BA^1`), `BA^k` does not
solve `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])`. -/
theorem thm_BLP_does_not_solve_bounded_color_class (k : ℕ → ℕ) (hk : IsSublinear k) :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
    ¬ BAkSolves Z2Z3OrLang Z2Z3OrElem k ∧ ¬ BLPAIPSolves Z2Z3OrLang Z2Z3OrElem :=
  ⟨(orTractable_Z2_Z3_counterexample k hk).2.2.1, (orTractable_Z2_Z3_counterexample k hk).2.1⟩

/-- **Theorem 5.7 (`thm:clap-does-not-solve-all`)**: `CLAP` does not solve
`CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])`. -/
theorem thm_clap_does_not_solve_all :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
    ¬ CLAPSolves Z2Z3OrLang Z2Z3OrElem :=
  (orTractable_Z2_Z3_counterexample (fun _ ↦ 3) (isSublinear_const 3)).2.2.2

/-- **Theorem 1.1 (`thm:mainResultInformal`)**: The `7`-element template
`OR_T[ℤ_2^[3], ℤ_3^[3]]` admits a Maltsev polymorphism and is solved by none of:
1. `ℤ`-affine `k`-consistency for any sublinear `k ∈ o(n)`,
2. `BLP+AIP`,
3. `BA^k` for any sublinear `k ∈ o(n)`, nor
4. `CLAP`. -/
theorem thm_mainResultInformal :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
    Fintype.card Z2Z3OrElem = 7 ∧
    HasMaltsevPolymorphism Z2Z3OrLang Z2Z3OrElem ∧
    (∀ k : ℕ → ℕ, IsSublinear k → ¬ ZAffineSolves Z2Z3OrLang Z2Z3OrElem k) ∧
    ¬ BLPAIPSolves Z2Z3OrLang Z2Z3OrElem ∧
    (∀ k : ℕ → ℕ, IsSublinear k → ¬ BAkSolves Z2Z3OrLang Z2Z3OrElem k) ∧
    ¬ CLAPSolves Z2Z3OrLang Z2Z3OrElem := by
  dsimp only
  let _ := cosetTemplate (Multiplicative (ZMod 2)) 3
  let _ := cosetTemplate (Multiplicative (ZMod 3)) 3
  let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
  have hcard : Fintype.card Z2Z3OrElem = 7 := by
    rw [card_orElem]; decide
  have hm2 : HasMaltsevPolymorphism (CosetLang (Multiplicative (ZMod 2)) 3)
      (Multiplicative (ZMod 2)) :=
    hasMaltsevPolymorphism_iff.mpr ⟨groupMaltsevOp _, isMaltsev_groupMaltsevOp _,
      isStructurePolymorphism_iff.mpr fun R ↦
        (isPolymorphism_groupMaltsevOp_iff _).mpr (Or.inr R.2.2.2)⟩
  have hm3 : HasMaltsevPolymorphism (CosetLang (Multiplicative (ZMod 3)) 3)
      (Multiplicative (ZMod 3)) :=
    hasMaltsevPolymorphism_iff.mpr ⟨groupMaltsevOp _, isMaltsev_groupMaltsevOp _,
      isStructurePolymorphism_iff.mpr fun R ↦
        (isPolymorphism_groupMaltsevOp_iff _).mpr (Or.inr R.2.2.2)⟩
  exact ⟨hcard, lem_maltsevForOrConstruction hm2 hm3,
    fun k hk ↦ thm_z_affine_does_not_solve_bounded_color_class k hk,
    (thm_BLP_does_not_solve_bounded_color_class (fun _ ↦ 1) (isSublinear_const 1)).2,
    fun k hk ↦ (thm_BLP_does_not_solve_bounded_color_class k hk).1,
    thm_clap_does_not_solve_all⟩

end Papers.arxiv_2407_09097
