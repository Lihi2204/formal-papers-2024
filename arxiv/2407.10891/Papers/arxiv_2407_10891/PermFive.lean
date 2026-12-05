module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10891.PermCoherence

/-!
# The 5-Permutahedron `Perm₄` and Higher Dependent Associativity

Formalizes the level-4 permutahedral coherence relation `Perm4` (the 5-permutahedron) and the
pointwise higher dependent associativity of `μ''` (`perm3GenHalf_assoc_apply`) from Part II of
Kolomatskaia, *You Wouldn't Permutahedron* (`arXiv:2407.10891`). Weak associators, source-erratum
counterexamples, and intended-domain witnesses live in `PermWitnesses.lean`.

## Main declarations

* `continuous_eval_perm2Gen`: joint continuity of triple evaluation for 2-fold dependent Moore
  paths into cubical Moore paths.
* `perm3GenHalf_assoc_apply`: pointwise strict higher dependent associativity of `μ''` (`main.tex`,
  line 764).
* `perm4Line`, `perm4LHS`, `perm4RHS`, `Perm4`, `perm4LHS_apply_of_le`, `perm4LHS_apply_of_ge`,
  `perm4RHS_apply_of_le`, `perm4RHS_apply_of_ge`: explicit 5-permutahedron coherence relation
  `(Perm X μ)₄` and its four boundary-branch evaluation formulas.

## Source correspondence

* Part II (`main.tex`, lines 719–747, 764): `perm4Line`, `perm4LHS`, `perm4RHS`, `Perm4`,
  `perm3GenHalf_assoc_apply`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

universe u v

public noncomputable section

open scoped Topology

/-! ### Private utility lemmas -/

section PrivateHelpers

variable {X : Type u} [TopologicalSpace X]

private theorem mulDeriv_congr_left {n₁ n₂ m : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    {A B₁ B₂ C : X} (hB : B₁ = B₂) (hn : n₁ = n₂)
    {AB₁ : MooreCubePath n₁ X (μ A B₁) (μ B₁ A)} {AB₂ : MooreCubePath n₂ X (μ A B₂) (μ B₂ A)}
    (hAB : ∀ (t₁ : MooreInterval n₁) (t₂ : MooreInterval n₂), (t₁ : ℝ) = (t₂ : ℝ) →
      AB₁ t₁ = AB₂ t₂)
    (AC : MooreCubePath m X (μ A C) (μ C A))
    (t₁ : MooreInterval (n₁ + m)) (t₂ : MooreInterval (n₂ + m)) (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    mulDeriv μ A B₁ C AB₁ AC t₁ = mulDeriv μ A B₂ C AB₂ AC t₂ := by
  subst hB; subst hn; obtain rfl : t₁ = t₂ := MooreInterval.ext ht
  rw [mulDeriv_def, mulDeriv_def]; split_ifs
  · congr 1; exact hAB _ _ rfl
  · rfl

private theorem mulDeriv_congr_right {n m₁ m₂ : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    {A B C₁ C₂ : X} (hC : C₁ = C₂) (hm : m₁ = m₂) (AB : MooreCubePath n X (μ A B) (μ B A))
    {AC₁ : MooreCubePath m₁ X (μ A C₁) (μ C₁ A)} {AC₂ : MooreCubePath m₂ X (μ A C₂) (μ C₂ A)}
    (hAC : ∀ (t₁ : MooreInterval m₁) (t₂ : MooreInterval m₂), (t₁ : ℝ) = (t₂ : ℝ) →
      AC₁ t₁ = AC₂ t₂)
    (t₁ : MooreInterval (n + m₁)) (t₂ : MooreInterval (n + m₂)) (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    mulDeriv μ A B C₁ AB AC₁ t₁ = mulDeriv μ A B C₂ AB AC₂ t₂ := by
  subst hC; subst hm; obtain rfl : t₁ = t₂ := MooreInterval.ext ht
  rw [mulDeriv_def, mulDeriv_def]; split_ifs
  · rfl
  · congr 1; exact hAC _ _ rfl

/-- Joint continuity of triple evaluation `(i, j, k) ↦ α i j k` for a 2-fold dependent Moore
path into a family of cubical Moore paths. -/
theorem continuous_eval_perm2Gen {n₁ n₂ n₃ : ℕ}
    {lhs rhs : MooreInterval n₁ → MooreInterval n₂ → X}
    {a : ∀ i, MooreCubePath n₃ X (lhs i (MooreInterval.zero n₂)) (rhs i (MooreInterval.zero n₂))}
    {b : ∀ i, MooreCubePath n₃ X (lhs i (MooreInterval.last n₂)) (rhs i (MooreInterval.last n₂))}
    {a₀ : MoorePathP n₂ (fun j ↦ MooreCubePath n₃ X (lhs (MooreInterval.zero n₁) j)
      (rhs (MooreInterval.zero n₁) j)) (a (MooreInterval.zero n₁)) (b (MooreInterval.zero n₁))}
    {b₀ : MoorePathP n₂ (fun j ↦ MooreCubePath n₃ X (lhs (MooreInterval.last n₁) j)
      (rhs (MooreInterval.last n₁) j)) (a (MooreInterval.last n₁)) (b (MooreInterval.last n₁))}
    (α : MoorePathP n₁
      (fun i ↦ MoorePathP n₂ (fun j ↦ MooreCubePath n₃ X (lhs i j) (rhs i j)) (a i) (b i))
      a₀ b₀) :
    Continuous fun p : (MooreInterval n₁ × MooreInterval n₂) × MooreInterval n₃ ↦
      α p.1.1 p.1.2 p.2 := by
  have heq : (fun p : (MooreInterval n₁ × MooreInterval n₂) × MooreInterval n₃ ↦
      α p.1.1 p.1.2 p.2) = fun p ↦ (α.ambientMap p.1.1 p.1.2) p.2 := by
    funext p
    have h1 : α.ambientMap p.1.1 = (α p.1.1).ambientMap := by rw [MoorePathP.ambientMap_apply]; rfl
    have h2 : (α p.1.1).ambientMap p.1.2 = (α p.1.1 p.1.2).toContinuousMap := by
      rw [MoorePathP.ambientMap_apply]; rfl
    rw [h1, h2, MooreCubePath.toContinuousMap_apply]
  rw [heq]
  exact (ContinuousEval.continuous_eval (F := C(MooreInterval n₃, X))).comp
    (((ContinuousEval.continuous_eval
      (F := C(MooreInterval n₂, C(MooreInterval n₃, X)))).comp
      (α.ambientMap.continuous.prodMap continuous_id)).prodMap continuous_id)

private theorem assoc_left_eq_right {n₁ n₂ n₃ : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    {A B₁ B₂ C₁ C₂ D : X} (hB : B₁ = μ B₂ C₁) (hC : C₂ = μ C₁ D)
    {nL nR : ℕ} (hnL : nL = n₁ + n₂) (hnR : nR = n₂ + n₃)
    {P₁ : MooreCubePath nL X (μ A B₁) (μ B₁ A)} {P₂ : MooreCubePath nR X (μ A C₂) (μ C₂ A)}
    {AB : MooreCubePath n₁ X (μ A B₂) (μ B₂ A)} {AC : MooreCubePath n₂ X (μ A C₁) (μ C₁ A)}
    {AD : MooreCubePath n₃ X (μ A D) (μ D A)}
    (hP₁ : ∀ (t₁ : MooreInterval nL) (t₂ : MooreInterval (n₁ + n₂)), (t₁ : ℝ) = (t₂ : ℝ) →
      P₁ t₁ = mulDeriv μ A B₂ C₁ AB AC t₂)
    (hP₂ : ∀ (t₁ : MooreInterval nR) (t₂ : MooreInterval (n₂ + n₃)), (t₁ : ℝ) = (t₂ : ℝ) →
      P₂ t₁ = mulDeriv μ A C₁ D AC AD t₂)
    (t₁ : MooreInterval (nL + n₃)) (t₂ : MooreInterval (n₁ + nR)) (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    mulDeriv μ A B₁ D P₁ AD t₁ = mulDeriv μ A B₂ C₂ AB P₂ t₂ := by
  have h1 := mulDeriv_congr_left μ hB hnL hP₁ AD t₁
    (MooreInterval.castHomeomorph (by omega : nL + n₃ = (n₁ + n₂) + n₃) t₁) (by simp)
  have h2 := mulDeriv_congr_right μ hC hnR AB hP₂ t₂
    (MooreInterval.castHomeomorph (by omega : n₁ + nR = n₁ + (n₂ + n₃)) t₂) (by simp)
  rw [h1, h2]
  exact (mulDeriv_assoc_apply μ A B₂ C₁ D AB AC AD _ _ (by simp [ht])).symm

private theorem leftProj_leftProj_eq (a b c : ℕ) {j₁ : MooreInterval ((a + b) + c)}
    {j₂ : MooreInterval (a + (b + c))} (hj : (j₁ : ℝ) = (j₂ : ℝ)) (h1 : (j₂ : ℝ) ≤ (a : ℝ))
    (h1' : (j₁ : ℝ) ≤ ((a + b : ℕ) : ℝ)) :
    MooreInterval.leftProj a b (MooreInterval.leftProj (a + b) c j₁) =
      MooreInterval.leftProj a (b + c) j₂ := by
  apply MooreInterval.ext
  rw [MooreInterval.coe_leftProj, MooreInterval.coe_leftProj, MooreInterval.coe_leftProj,
    min_eq_left h1', hj, min_eq_left h1]

private theorem rightProj_leftProj_eq (a b c : ℕ) {j₁ : MooreInterval ((a + b) + c)}
    {j₂ : MooreInterval (a + (b + c))} (hj : (j₁ : ℝ) = (j₂ : ℝ)) (h1 : (a : ℝ) ≤ (j₂ : ℝ))
    (h2 : (j₁ : ℝ) ≤ ((a + b : ℕ) : ℝ)) :
    MooreInterval.rightProj a b (MooreInterval.leftProj (a + b) c j₁) =
      MooreInterval.leftProj b c (MooreInterval.rightProj a (b + c) j₂) := by
  have h2' : (j₂ : ℝ) ≤ (a : ℝ) + (b : ℝ) := by rw [← hj]; exact_mod_cast h2
  apply MooreInterval.ext
  rw [MooreInterval.coe_rightProj, MooreInterval.coe_leftProj, min_eq_left h2,
    MooreInterval.coe_leftProj, MooreInterval.coe_rightProj,
    max_eq_left (sub_nonneg.2 h1), hj, min_eq_left (by linarith), max_eq_left (sub_nonneg.2 h1)]

private theorem rightProj_rightProj_eq (a b c : ℕ) {j₁ : MooreInterval ((a + b) + c)}
    {j₂ : MooreInterval (a + (b + c))} (hj : (j₁ : ℝ) = (j₂ : ℝ)) (h1 : (a : ℝ) ≤ (j₂ : ℝ)) :
    MooreInterval.rightProj (a + b) c j₁ =
      MooreInterval.rightProj b c (MooreInterval.rightProj a (b + c) j₂) := by
  apply MooreInterval.ext
  rw [MooreInterval.coe_rightProj, MooreInterval.coe_rightProj, MooreInterval.coe_rightProj,
    max_eq_left (sub_nonneg.2 h1)]
  push_cast; rw [hj, sub_sub]

private theorem leftProj21_le {k : MooreInterval 3} (h1 : (k : ℝ) ≤ 1) :
    (MooreInterval.leftProj 2 1 k : ℝ) ≤ 1 := by
  rw [MooreInterval.coe_leftProj, min_eq_left (by push_cast; linarith)]; exact h1

private theorem leftProj21_ge {k : MooreInterval 3} (h1 : 1 ≤ (k : ℝ)) (h2 : (k : ℝ) ≤ 2) :
    1 ≤ (MooreInterval.leftProj 2 1 k : ℝ) := by
  rw [MooreInterval.coe_leftProj, min_eq_left (by simpa using h2)]; exact h1

private theorem rightProj12_le {k : MooreInterval 3} (h1 : 1 ≤ (k : ℝ)) (h2 : (k : ℝ) ≤ 2) :
    (MooreInterval.rightProj 1 2 k : ℝ) ≤ 1 := by
  rw [MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 (by simpa using h1))]
  push_cast; linarith

private theorem rightProj12_ge {k : MooreInterval 3} (h2 : 2 ≤ (k : ℝ)) :
    1 ≤ (MooreInterval.rightProj 1 2 k : ℝ) := by
  rw [MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 (by push_cast; linarith))]
  push_cast; linarith

/-- Pointwise evaluation of the ambient map of a fiber in `perm3GenLine`. -/
theorem val_perm3Gen_eval {nB nC nD nBC nBD nCD : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A)) (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A)) (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (CD : MooreCubePath nCD X (μ C D) (μ D C)) (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD) (i : MooreInterval nCD)
    (α : perm3GenLine μ A B AB C AC BC D AD BD CD ACD BCD i)
    (j : MooreInterval (nBC + nBD)) (k : MooreInterval (nB + (nC + nD))) :
    (HasAmbientSpace.val
      (Y := perm3GenLine μ A B AB C AC BC D AD BD CD ACD BCD) i α j) k = α j k := by
  change (α.ambientMap j) k = α j k; rw [MoorePathP.ambientMap_apply]; rfl

end PrivateHelpers

/-! ### Section A: Higher dependent associativity of `μ''` and the 5-permutahedron `Perm4` -/

section Perm4AssocSection

variable {X : Type u} [TopologicalSpace X]

/-- Pointwise strict higher dependent associativity of `μ''` (`perm3GenHalf`) on cubical Moore
paths (`main.tex`, line 764): the left-associated `μ''` (grouping `((C, D), E)`) and the
right-associated `μ''` (grouping `(C, (D, E))`) agree pointwise at identical real coordinates
`(j, k)` in `[0, nBC + nBD + nBE] × [0, nB + nC + nD + nE]`. -/
theorem perm3GenHalf_assoc_apply {nB nC nD nE nBC nBD nBE : ℕ}
    (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B)) (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B)) (ABD : Perm2Gen X μ A B AB D AD BD)
    (E : X) (AE : MooreCubePath nE X (μ A E) (μ E A))
    (BE : MooreCubePath nBE X (μ B E) (μ E B)) (ABE : Perm2Gen X μ A B AB E AE BE)
    (P_CD : MooreCubePath (nBC + nBD) X (μ B (μ C D)) (μ (μ C D) B))
    (hP_CD : ∀ j, P_CD j = mulDeriv μ B C D BC BD j)
    (P_DE : MooreCubePath (nBD + nBE) X (μ B (μ D E)) (μ (μ D E) B))
    (hP_DE : ∀ j, P_DE j = mulDeriv μ B D E BD BE j)
    (P_L : MooreCubePath ((nBC + nBD) + nBE) X (μ B (μ (μ C D) E)) (μ (μ (μ C D) E) B))
    (hP_L : ∀ j, P_L j = mulDeriv μ B (μ C D) E P_CD BE j)
    (P_R : MooreCubePath (nBC + (nBD + nBE)) X (μ B (μ C (μ D E))) (μ (μ C (μ D E)) B))
    (hP_R : ∀ j, P_R j = mulDeriv μ B C (μ D E) BC P_DE j)
    (j₁ : MooreInterval ((nBC + nBD) + nBE)) (j₂ : MooreInterval (nBC + (nBD + nBE)))
    (hj : (j₁ : ℝ) = (j₂ : ℝ))
    (k₁ : MooreInterval (nB + ((nC + nD) + nE))) (k₂ : MooreInterval (nB + (nC + (nD + nE))))
    (hk : (k₁ : ℝ) = (k₂ : ℝ)) :
    perm3GenHalf μ A B AB (μ C D) (mulDeriv μ A C D AC AD) P_CD
        (perm3GenHalf μ A B AB C AC BC ABC D AD BD ABD rfl
          (mulDeriv μ A C D AC AD) (fun _ ↦ rfl) P_CD hP_CD)
        E AE BE ABE rfl
        (mulDeriv μ A (μ C D) E (mulDeriv μ A C D AC AD) AE) (fun _ ↦ rfl)
        P_L hP_L j₁ k₁ =
      perm3GenHalf μ A B AB C AC BC ABC (μ D E) (mulDeriv μ A D E AD AE) P_DE
        (perm3GenHalf μ A B AB D AD BD ABD E AE BE ABE rfl
          (mulDeriv μ A D E AD AE) (fun _ ↦ rfl) P_DE hP_DE)
        rfl
        (mulDeriv μ A C (μ D E) AC (mulDeriv μ A D E AD AE)) (fun _ ↦ rfl)
        P_R hP_R j₂ k₂ := by
  let L₁ := perm3GenHalf μ A B AB C AC BC ABC D AD BD ABD rfl
    (mulDeriv μ A C D AC AD) (fun _ ↦ rfl) P_CD hP_CD
  let R₁ := perm3GenHalf μ A B AB D AD BD ABD E AE BE ABE rfl
    (mulDeriv μ A D E AD AE) (fun _ ↦ rfl) P_DE hP_DE
  change perm3GenHalf μ A B AB (μ C D) (mulDeriv μ A C D AC AD) P_CD L₁ E AE BE ABE rfl _ _
      P_L hP_L j₁ k₁ =
    perm3GenHalf μ A B AB C AC BC ABC (μ D E) (mulDeriv μ A D E AD AE) P_DE R₁ rfl _ _
      P_R hP_R j₂ k₂
  rcases le_total (j₂ : ℝ) (nBC : ℝ) with h1 | h1
  · have h1' : (j₁ : ℝ) ≤ ((nBC + nBD : ℕ) : ℝ) := by
      rw [hj]; exact h1.trans (by exact_mod_cast Nat.le_add_right nBC nBD)
    have h1_left : (MooreInterval.leftProj (nBC + nBD) nBE j₁ : ℝ) ≤ (nBC : ℝ) := by
      rw [MooreInterval.coe_leftProj, min_eq_left h1', hj]; exact h1
    rw [perm3GenHalf_apply_of_le μ A B AB (μ C D) _ P_CD L₁ E AE BE ABE rfl _ _ P_L hP_L h1' k₁,
      perm3GenHalf_apply_of_le μ A B AB C AC BC ABC (μ D E) _ P_DE R₁ rfl _ _ P_R hP_R h1 k₂]
    have hproj := leftProj_leftProj_eq nBC nBD nBE hj h1 h1'
    set r := MooreInterval.leftProj nBC (nBD + nBE) j₂
    refine assoc_left_eq_right μ
      (by rw [hP_CD, mulDeriv_apply_of_le μ B C D BC BD h1_left, hproj]) rfl
      (Nat.add_assoc nB nC nD).symm rfl
      (fun t₁ t₂ ht ↦ by
        rw [perm3GenHalf_apply_of_le μ A B AB C AC BC ABC D AD BD ABD rfl
          (mulDeriv μ A C D AC AD) (fun _ ↦ rfl) P_CD hP_CD h1_left t₁, hproj]
        congr 1; exact MooreInterval.ext (by simpa using ht))
      (fun t₁ t₂ ht ↦ by congr 1; exact MooreInterval.ext ht) _ _ (by simp [hk])
  · rcases le_total (j₁ : ℝ) ((nBC + nBD : ℕ) : ℝ) with h2 | h2
    · have h1_left : (nBC : ℝ) ≤ (MooreInterval.leftProj (nBC + nBD) nBE j₁ : ℝ) := by
        rw [MooreInterval.coe_leftProj, min_eq_left h2, hj]; exact h1
      have h2_right : (MooreInterval.rightProj nBC (nBD + nBE) j₂ : ℝ) ≤ (nBD : ℝ) := by
        rw [MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 h1)]
        have h2' : (j₂ : ℝ) ≤ (nBC : ℝ) + (nBD : ℝ) := by rw [← hj]; exact_mod_cast h2
        linarith
      rw [perm3GenHalf_apply_of_le μ A B AB (μ C D) _ P_CD L₁ E AE BE ABE rfl _ _ P_L hP_L h2 k₁,
        perm3GenHalf_apply_of_ge μ A B AB C AC BC ABC (μ D E) _ P_DE R₁ rfl _ _ P_R hP_R h1 k₂]
      have hproj := rightProj_leftProj_eq nBC nBD nBE hj h1 h2
      set r := MooreInterval.leftProj nBD nBE (MooreInterval.rightProj nBC (nBD + nBE) j₂)
      refine assoc_left_eq_right μ
        (by rw [hP_CD, mulDeriv_apply_of_ge μ B C D BC BD h1_left, hproj])
        (by rw [hP_DE, mulDeriv_apply_of_le μ B D E BD BE h2_right])
        (Nat.add_left_comm nC nB nD).symm (Nat.add_assoc nB nD nE).symm
        (fun t₁ t₂ ht ↦ by
          rw [perm3GenHalf_apply_of_ge μ A B AB C AC BC ABC D AD BD ABD rfl
            (mulDeriv μ A C D AC AD) (fun _ ↦ rfl) P_CD hP_CD h1_left t₁, hproj]
          congr 1; exact MooreInterval.ext (by simpa using ht))
        (fun t₁ t₂ ht ↦ by
          rw [perm3GenHalf_apply_of_le μ A B AB D AD BD ABD E AE BE ABE rfl
            (mulDeriv μ A D E AD AE) (fun _ ↦ rfl) P_DE hP_DE h2_right t₁]
          congr 1; exact MooreInterval.ext (by simpa using ht)) _ _ (by simp [hk])
    · have h2_right : (nBD : ℝ) ≤ (MooreInterval.rightProj nBC (nBD + nBE) j₂ : ℝ) := by
        rw [MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 h1)]
        have h2' : (nBC : ℝ) + (nBD : ℝ) ≤ (j₂ : ℝ) := by rw [← hj]; exact_mod_cast h2
        linarith
      rw [perm3GenHalf_apply_of_ge μ A B AB (μ C D) _ P_CD L₁ E AE BE ABE rfl _ _ P_L hP_L h2 k₁,
        perm3GenHalf_apply_of_ge μ A B AB C AC BC ABC (μ D E) _ P_DE R₁ rfl _ _ P_R hP_R h1 k₂]
      have hproj := rightProj_rightProj_eq nBC nBD nBE hj h1
      set r := MooreInterval.rightProj nBD nBE (MooreInterval.rightProj nBC (nBD + nBE) j₂)
      rw [hproj]
      refine assoc_left_eq_right μ rfl
        (by rw [hP_DE, mulDeriv_apply_of_ge μ B D E BD BE h2_right]) rfl
        (Nat.add_left_comm nD nB nE).symm
        (fun t₁ t₂ ht ↦ by congr 1; exact MooreInterval.ext ht)
        (fun t₁ t₂ ht ↦ by
          rw [perm3GenHalf_apply_of_ge μ A B AB D AD BD ABD E AE BE ABE rfl
            (mulDeriv μ A D E AD AE) (fun _ ↦ rfl) P_DE hP_DE h2_right t₁]
          congr 1; exact MooreInterval.ext (by simpa using ht)) _ _ (by simp [hk])

/-- Bundled fiber data over `xDE = μ D E` used symmetrically for both endpoints of `Perm4`. -/
private structure Perm4HalfData (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D) (ABD : Perm2 X μ A B AB D AD BD)
    (CD : Perm1 X μ C D) (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    (E : X) (AE : Perm1 X μ A E) (BE : Perm1 X μ B E) (ABE : Perm2 X μ A B AB E AE BE)
    (CE : Perm1 X μ C E) (ACE : Perm2 X μ A C AC E AE CE) (BCE : Perm2 X μ B C BC E BE CE)
    (xDE : X) (ADEx : MooreCubePath 2 X (μ A xDE) (μ xDE A))
    (BDEx : MooreCubePath 2 X (μ B xDE) (μ xDE B))
    (ABDEx : Perm2Gen X μ A B AB xDE ADEx BDEx)
    (CDEx : MooreCubePath 2 X (μ C xDE) (μ xDE C))
    (ACDEx : Perm2Gen X μ A C AC xDE ADEx CDEx)
    (BCDEx : Perm2Gen X μ B C BC xDE BDEx CDEx) : Prop where
  hxDE : μ D E = xDE
  hADEx : ∀ t, ADEx t = mulDeriv μ A D E AD AE t
  hBDEx : ∀ t, BDEx t = mulDeriv μ B D E BD BE t
  hABDEx_le : ∀ {j : MooreInterval 2} (_ : (j : ℝ) ≤ (1 : ℝ)) (k : MooreInterval 3),
    ABDEx j k = mulDeriv μ A (BD (MooreInterval.leftProj 1 1 j)) E
      (ABD (MooreInterval.leftProj 1 1 j)) AE k
  hABDEx_ge : ∀ {j : MooreInterval 2} (_ : (1 : ℝ) ≤ (j : ℝ)) (k : MooreInterval 3),
    ABDEx j k = mulDeriv μ A D (BE (MooreInterval.rightProj 1 1 j)) AD
      (ABE (MooreInterval.rightProj 1 1 j)) k
  hCDEx : ∀ j, CDEx j = mulDeriv μ C D E CD CE j
  hACDEx_le : ∀ {j : MooreInterval 2} (_ : (j : ℝ) ≤ (1 : ℝ)) (k : MooreInterval 3),
    ACDEx j k = mulDeriv μ A (CD (MooreInterval.leftProj 1 1 j)) E
      (ACD (MooreInterval.leftProj 1 1 j)) AE k
  hACDEx_ge : ∀ {j : MooreInterval 2} (_ : (1 : ℝ) ≤ (j : ℝ)) (k : MooreInterval 3),
    ACDEx j k = mulDeriv μ A D (CE (MooreInterval.rightProj 1 1 j)) AD
      (ACE (MooreInterval.rightProj 1 1 j)) k
  hBCDEx_le : ∀ {j : MooreInterval 2} (_ : (j : ℝ) ≤ (1 : ℝ)) (k : MooreInterval 3),
    BCDEx j k = mulDeriv μ B (CD (MooreInterval.leftProj 1 1 j)) E
      (BCD (MooreInterval.leftProj 1 1 j)) BE k
  hBCDEx_ge : ∀ {j : MooreInterval 2} (_ : (1 : ℝ) ≤ (j : ℝ)) (k : MooreInterval 3),
    BCDEx j k = mulDeriv μ B D (CE (MooreInterval.rightProj 1 1 j)) BD
      (BCE (MooreInterval.rightProj 1 1 j)) k

end Perm4AssocSection

end

noncomputable section Perm4HalfSection

variable {X : Type u} [TopologicalSpace X] {μ : X → X → X} [IsStrictlyAssociativeMul X μ]
  {A B : X} {AB : Perm1 X μ A B} {C : X} {AC : Perm1 X μ A C} {BC : Perm1 X μ B C}
  {ABC : Perm2 X μ A B AB C AC BC} {D : X} {AD : Perm1 X μ A D} {BD : Perm1 X μ B D}
  {ABD : Perm2 X μ A B AB D AD BD} {CD : Perm1 X μ C D} {ACD : Perm2 X μ A C AC D AD CD}
  {BCD : Perm2 X μ B C BC D BD CD} {E : X} {AE : Perm1 X μ A E} {BE : Perm1 X μ B E}
  {ABE : Perm2 X μ A B AB E AE BE} {CE : Perm1 X μ C E} {ACE : Perm2 X μ A C AC E AE CE}
  {BCE : Perm2 X μ B C BC E BE CE} {xDE : X} {ADEx : MooreCubePath 2 X (μ A xDE) (μ xDE A)}
  {BDEx : MooreCubePath 2 X (μ B xDE) (μ xDE B)} {ABDEx : Perm2Gen X μ A B AB xDE ADEx BDEx}
  {CDEx : MooreCubePath 2 X (μ C xDE) (μ xDE C)} {ACDEx : Perm2Gen X μ A C AC xDE ADEx CDEx}
  {BCDEx : Perm2Gen X μ B C BC xDE BDEx CDEx}
  (ABCD : Perm3 X μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD)
  (ABCE : Perm3 X μ A B AB C AC BC ABC E AE BE ABE CE ACE BCE)
  (h : Perm4HalfData μ A B AB C AC BC D AD BD ABD CD ACD BCD E AE BE ABE CE ACE BCE
    xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx)

private def perm4HalfAlphaFun (j : MooreInterval 1) :
    perm3GenLine μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx (MooreInterval.inl 1 1 j) :=
  perm3GenHalf μ A B AB (CD j) (ACD j) (BCD j) (ABCD j) E AE BE ABE
    (by rw [h.hCDEx, mulDeriv_apply_inl]) (ACDEx (MooreInterval.inl 1 1 j))
    (fun t ↦ by rw [h.hACDEx_le (by simpa using j.le_natCast) t, MooreInterval.leftProj_inl])
    (BCDEx (MooreInterval.inl 1 1 j))
    (fun k ↦ by rw [h.hBCDEx_le (by simpa using j.le_natCast) k, MooreInterval.leftProj_inl])

private def perm4HalfBetaFun (j : MooreInterval 1) :
    perm3GenLine μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx (MooreInterval.inr 1 1 j) :=
  perm3GenHalf μ A B AB D AD BD ABD (CE j) (ACE j) (BCE j) (ABCE j)
    (by rw [h.hCDEx, mulDeriv_apply_inr]) (ACDEx (MooreInterval.inr 1 1 j))
    (fun t ↦ by rw [h.hACDEx_ge (by simp [j.nonneg]) t, MooreInterval.rightProj_inr])
    (BCDEx (MooreInterval.inr 1 1 j))
    (fun k ↦ by rw [h.hBCDEx_ge (by simp [j.nonneg]) k, MooreInterval.rightProj_inr])

private theorem perm4HalfAlphaFun_le (j : MooreInterval 1) {k : MooreInterval 3}
    (hk : (k : ℝ) ≤ (2 : ℝ)) (l : MooreInterval 4) :
    perm4HalfAlphaFun ABCD h j k l =
      mulDeriv μ A (BCD j (MooreInterval.leftProj 2 1 k)) E
        (ABCD j (MooreInterval.leftProj 2 1 k)) AE l := by
  refine (perm3GenHalf_apply_of_le μ A B AB (CD j) (ACD j) (BCD j) (ABCD j) E AE BE ABE _
    (ACDEx (MooreInterval.inl 1 1 j)) _ (BCDEx (MooreInterval.inl 1 1 j)) _
    (by simpa using hk) l).trans ?_
  congr 1; apply MooreInterval.ext; simp

private theorem perm4HalfAlphaFun_ge (j : MooreInterval 1) {k : MooreInterval 3}
    (hk : (2 : ℝ) ≤ (k : ℝ)) (l : MooreInterval 4) :
    perm4HalfAlphaFun ABCD h j k l =
      mulDeriv μ A (CD j) (BE (MooreInterval.rightProj 2 1 k))
        (ACD j) (ABE (MooreInterval.rightProj 2 1 k)) l := by
  refine (perm3GenHalf_apply_of_ge μ A B AB (CD j) (ACD j) (BCD j) (ABCD j) E AE BE ABE _
    (ACDEx (MooreInterval.inl 1 1 j)) _ (BCDEx (MooreInterval.inl 1 1 j)) _
    (by simpa using hk) l).trans ?_
  congr 1; apply MooreInterval.ext; simp

private theorem perm4HalfBetaFun_le (j : MooreInterval 1) {k : MooreInterval 3}
    (hk : (k : ℝ) ≤ (1 : ℝ)) (l : MooreInterval 4) :
    perm4HalfBetaFun ABCE h j k l =
      mulDeriv μ A (BD (MooreInterval.leftProj 1 2 k)) (CE j)
        (ABD (MooreInterval.leftProj 1 2 k)) (ACE j) l := by
  refine (perm3GenHalf_apply_of_le μ A B AB D AD BD ABD (CE j) (ACE j) (BCE j) (ABCE j) _
    (ACDEx (MooreInterval.inr 1 1 j)) _ (BCDEx (MooreInterval.inr 1 1 j)) _
    (by simpa using hk) l).trans ?_
  congr 1; apply MooreInterval.ext; simp

private theorem perm4HalfBetaFun_ge (j : MooreInterval 1) {k : MooreInterval 3}
    (hk : (1 : ℝ) ≤ (k : ℝ)) (l : MooreInterval 4) :
    perm4HalfBetaFun ABCE h j k l =
      mulDeriv μ A D (BCE j (MooreInterval.rightProj 1 2 k))
        AD (ABCE j (MooreInterval.rightProj 1 2 k)) l := by
  refine (perm3GenHalf_apply_of_ge μ A B AB D AD BD ABD (CE j) (ACE j) (BCE j) (ABCE j) _
    (ACDEx (MooreInterval.inr 1 1 j)) _ (BCDEx (MooreInterval.inr 1 1 j)) _
    (by simpa using hk) l).trans ?_
  congr 1; apply MooreInterval.ext; simp

private theorem perm4Half_source_eq (k : MooreInterval 3) (l : MooreInterval 4) :
    perm4HalfAlphaFun ABCD h (MooreInterval.zero 1) k l =
      perm3GenLHS μ A B AB C AC BC ABC xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx k l := by
  rcases le_total (k : ℝ) (1 : ℝ) with hk1 | hk1
  · have hk2 : (k : ℝ) ≤ (2 : ℝ) := by linarith
    rw [perm4HalfAlphaFun_le ABCD h _ hk2 l,
      perm3GenLHS_apply_of_le μ A B AB C AC BC ABC xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx
        (by simpa using hk1) l]
    have hlp := leftProj21_le hk1
    have hproj := leftProj_leftProj_eq 1 1 1 rfl (by simpa using hk1) (by simpa using hk2)
    refine assoc_left_eq_right μ (AC := AD) ?_ ?_ rfl rfl ?_ ?_ _ _ (by simp)
    · rw [BCD.apply_zero, perm2LHS_apply, mulDeriv_apply_of_le μ B C D BC BD
        (by simpa only [Nat.cast_one] using hlp), hproj]
    · exact h.hxDE.symm
    · intro t₁ t₂ ht
      rw [ABCD.apply_zero, perm3LHS_apply_of_le μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD hlp,
        hproj]
      congr 1; exact MooreInterval.ext ht
    · intro t₁ t₂ ht; rw [h.hADEx]; congr 1; exact MooreInterval.ext ht
  · have hk1' : ((1 : ℕ) : ℝ) ≤ (k : ℝ) := by simpa using hk1
    rcases le_total (k : ℝ) (2 : ℝ) with hk2 | hk2
    · rw [perm4HalfAlphaFun_le ABCD h _ hk2 l,
        perm3GenLHS_apply_of_ge μ A B AB C AC BC ABC xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx hk1' l]
      have hlp := leftProj21_ge hk1 hk2; have hrp := rightProj12_le hk1 hk2
      have hproj := rightProj_leftProj_eq 1 1 1 rfl hk1' (by simpa using hk2)
      refine assoc_left_eq_right μ
        (AC := ABD (MooreInterval.rightProj 1 1 (MooreInterval.leftProj 2 1 k)))
        ?_ ?_ rfl rfl ?_ ?_ _ _ (by simp)
      · rw [BCD.apply_zero, perm2LHS_apply, mulDeriv_apply_of_ge μ B C D BC BD
          (by simpa only [Nat.cast_one] using hlp)]
      · rw [h.hBDEx, mulDeriv_apply_of_le μ B D E BD BE
          (by simpa only [Nat.cast_one] using hrp), hproj]
      · intro t₁ t₂ ht
        rw [ABCD.apply_zero, perm3LHS_apply_of_ge μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD hlp]
        congr 1; exact MooreInterval.ext ht
      · intro t₁ t₂ ht; rw [h.hABDEx_le hrp, hproj]; congr 1; exact MooreInterval.ext ht
    · rw [perm4HalfAlphaFun_ge ABCD h _ hk2 l,
        perm3GenLHS_apply_of_ge μ A B AB C AC BC ABC xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx hk1' l]
      have hrp := rightProj12_ge hk2
      rw [rightProj_rightProj_eq 1 1 1 rfl hk1']
      refine assoc_left_eq_right μ (AC := AD) ?_ ?_ rfl rfl ?_ ?_ _ _ (by simp)
      · exact CD.apply_zero
      · rw [h.hBDEx, mulDeriv_apply_of_ge μ B D E BD BE (by simpa only [Nat.cast_one] using hrp)]
      · intro t₁ t₂ ht; rw [ACD.apply_zero, perm2LHS_apply]; congr 1; exact MooreInterval.ext ht
      · intro t₁ t₂ ht; rw [h.hABDEx_ge hrp]; congr 1; exact MooreInterval.ext ht

private theorem perm4Half_seam_eq (k : MooreInterval 3) (l : MooreInterval 4) :
    perm4HalfAlphaFun ABCD h (MooreInterval.last 1) k l =
      perm4HalfBetaFun ABCE h (MooreInterval.zero 1) k l := by
  rcases le_total (k : ℝ) (1 : ℝ) with hk1 | hk1
  · have hk2 : (k : ℝ) ≤ (2 : ℝ) := by linarith
    rw [perm4HalfAlphaFun_le ABCD h _ hk2 l, perm4HalfBetaFun_le ABCE h _ hk1 l]
    have hlp := leftProj21_le hk1
    have hproj := leftProj_leftProj_eq 1 1 1 rfl (by simpa using hk1) (by simpa using hk2)
    refine assoc_left_eq_right μ (AC := AC) ?_ ?_ rfl rfl ?_ ?_ _ _ rfl
    · rw [BCD.apply_last, perm2RHS_apply, mulDeriv_apply_of_le μ B D C BD BC
        (by simpa only [Nat.cast_one] using hlp), hproj]
    · exact CE.apply_zero
    · intro t₁ t₂ ht
      rw [ABCD.apply_last, perm3RHS_apply_of_le μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD hlp,
        hproj]
      congr 1; exact MooreInterval.ext ht
    · intro t₁ t₂ ht; rw [ACE.apply_zero, perm2LHS_apply]; congr 1; exact MooreInterval.ext ht
  · have hk1' : ((1 : ℕ) : ℝ) ≤ (k : ℝ) := by simpa using hk1
    rcases le_total (k : ℝ) (2 : ℝ) with hk2 | hk2
    · rw [perm4HalfAlphaFun_le ABCD h _ hk2 l, perm4HalfBetaFun_ge ABCE h _ hk1 l]
      have hlp := leftProj21_ge hk1 hk2; have hrp := rightProj12_le hk1 hk2
      have hproj := rightProj_leftProj_eq 1 1 1 rfl hk1' (by simpa using hk2)
      refine assoc_left_eq_right μ
        (AC := ABC (MooreInterval.rightProj 1 1 (MooreInterval.leftProj 2 1 k)))
        ?_ ?_ rfl rfl ?_ ?_ _ _ rfl
      · rw [BCD.apply_last, perm2RHS_apply, mulDeriv_apply_of_ge μ B D C BD BC
          (by simpa only [Nat.cast_one] using hlp)]
      · rw [BCE.apply_zero, perm2LHS_apply, mulDeriv_apply_of_le μ B C E BC BE
          (by simpa only [Nat.cast_one] using hrp), hproj]
      · intro t₁ t₂ ht
        rw [ABCD.apply_last, perm3RHS_apply_of_ge μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD hlp]
        congr 1; exact MooreInterval.ext ht
      · intro t₁ t₂ ht
        rw [ABCE.apply_zero, perm3LHS_apply_of_le μ A B AB C AC BC ABC E AE BE ABE CE ACE BCE hrp,
          hproj]
        congr 1; exact MooreInterval.ext ht
    · rw [perm4HalfAlphaFun_ge ABCD h _ hk2 l, perm4HalfBetaFun_ge ABCE h _ hk1 l]
      have hrp := rightProj12_ge hk2
      rw [rightProj_rightProj_eq 1 1 1 rfl hk1']
      refine assoc_left_eq_right μ (AC := AC) ?_ ?_ rfl rfl ?_ ?_ _ _ rfl
      · exact CD.apply_last
      · rw [BCE.apply_zero, perm2LHS_apply, mulDeriv_apply_of_ge μ B C E BC BE
          (by simpa only [Nat.cast_one] using hrp)]
      · intro t₁ t₂ ht; rw [ACD.apply_last, perm2RHS_apply]; congr 1; exact MooreInterval.ext ht
      · intro t₁ t₂ ht
        rw [ABCE.apply_zero, perm3LHS_apply_of_ge μ A B AB C AC BC ABC E AE BE ABE CE ACE BCE hrp]
        congr 1; exact MooreInterval.ext ht

private theorem perm4Half_target_eq (k : MooreInterval 3) (l : MooreInterval 4) :
    perm4HalfBetaFun ABCE h (MooreInterval.last 1) k l =
      perm3GenRHS μ A B AB C AC BC ABC xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx k l := by
  let k' := MooreInterval.castHomeomorph (Nat.add_comm 2 1).symm k
  have hk' : (k' : ℝ) = (k : ℝ) := MooreInterval.coe_castHomeomorph _ k
  rcases le_total (k : ℝ) (1 : ℝ) with hk1 | hk1
  · have hk2' : (k : ℝ) ≤ ((2 : ℕ) : ℝ) := by push_cast; linarith
    rw [perm4HalfBetaFun_le ABCE h _ hk1 l,
      perm3GenRHS_apply_of_le μ A B AB C AC BC ABC xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx hk2' l]
    have hlp : (MooreInterval.leftProj 2 1 k' : ℝ) ≤ (1 : ℝ) := by
      rw [MooreInterval.coe_leftProj, hk', min_eq_left hk2']; exact hk1
    have hproj :=
      (leftProj_leftProj_eq 1 1 1 hk' (by simpa using hk1) (by rw [hk']; exact hk2')).symm
    symm
    refine assoc_left_eq_right μ (AC := AE) ?_ ?_ rfl rfl ?_ ?_ _ _ (by simp)
    · rw [h.hBDEx, mulDeriv_apply_of_le μ B D E BD BE
        (by simpa only [Nat.cast_one] using hlp), hproj]
    · exact CE.apply_last
    · intro t₁ t₂ ht; rw [h.hABDEx_le hlp, hproj]; congr 1; exact MooreInterval.ext ht
    · intro t₁ t₂ ht; rw [ACE.apply_last, perm2RHS_apply]; congr 1; exact MooreInterval.ext ht
  · have hk1' : ((1 : ℕ) : ℝ) ≤ (k : ℝ) := by simpa using hk1
    rcases le_total (k : ℝ) (2 : ℝ) with hk2 | hk2
    · have hk2' : (k : ℝ) ≤ ((2 : ℕ) : ℝ) := by simpa using hk2
      rw [perm4HalfBetaFun_ge ABCE h _ hk1 l,
        perm3GenRHS_apply_of_le μ A B AB C AC BC ABC xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx hk2' l]
      have hlp : (1 : ℝ) ≤ (MooreInterval.leftProj 2 1 k' : ℝ) := by
        rw [MooreInterval.coe_leftProj, hk', min_eq_left hk2']; exact hk1
      have hrp := rightProj12_le hk1 hk2
      have hproj := (rightProj_leftProj_eq 1 1 1 hk' hk1' (by rw [hk']; exact hk2')).symm
      symm
      refine assoc_left_eq_right μ
        (AC := ABE (MooreInterval.rightProj 1 1 (MooreInterval.leftProj 2 1 k')))
        ?_ ?_ rfl rfl ?_ ?_ _ _ (by simp)
      · rw [h.hBDEx, mulDeriv_apply_of_ge μ B D E BD BE (by simpa only [Nat.cast_one] using hlp)]
      · rw [BCE.apply_last, perm2RHS_apply, mulDeriv_apply_of_le μ B E C BE BC
          (by simpa only [Nat.cast_one] using hrp), hproj]
      · intro t₁ t₂ ht; rw [h.hABDEx_ge hlp]; congr 1; exact MooreInterval.ext ht
      · intro t₁ t₂ ht
        rw [ABCE.apply_last, perm3RHS_apply_of_le μ A B AB C AC BC ABC E AE BE ABE CE ACE BCE
          hrp, hproj]
        congr 1; exact MooreInterval.ext ht
    · rw [perm4HalfBetaFun_ge ABCE h _ hk1 l,
        perm3GenRHS_apply_of_ge μ A B AB C AC BC ABC xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx
          (by simpa using hk2) l]
      have hrp := rightProj12_ge hk2
      have hproj := (rightProj_rightProj_eq 1 1 1 hk' hk1').symm
      rw [← hproj]
      symm
      refine assoc_left_eq_right μ (AC := AE) ?_ ?_ rfl rfl ?_ ?_ _ _ (by simp)
      · exact h.hxDE.symm
      · rw [BCE.apply_last, perm2RHS_apply, mulDeriv_apply_of_ge μ B E C BE BC
          (by simpa only [Nat.cast_one] using hrp), hproj]
      · intro t₁ t₂ ht; rw [h.hADEx]; congr 1; exact MooreInterval.ext ht
      · intro t₁ t₂ ht
        rw [ABCE.apply_last, perm3RHS_apply_of_ge μ A B AB C AC BC ABC E AE BE ABE CE ACE BCE
          hrp, hproj]
        congr 1; exact MooreInterval.ext ht

private theorem continuous_perm4Half_piece (idx : MooreInterval 1 → MooreInterval 2)
    (funVal : ∀ j : MooreInterval 1,
      perm3GenLine μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx (idx j))
    (c : ℝ) {f₁ f₂ : (MooreInterval 1 × MooreInterval 3) × MooreInterval 4 → X}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hle : ∀ j {k : MooreInterval 3}, (k : ℝ) ≤ c → ∀ l : MooreInterval 4,
      funVal j k l = f₁ ((j, k), l))
    (hge : ∀ j {k : MooreInterval 3}, c ≤ (k : ℝ) → ∀ l : MooreInterval 4,
      funVal j k l = f₂ ((j, k), l)) :
    Continuous fun j : MooreInterval 1 ↦
      HasAmbientSpace.val (Y := fun t ↦ perm3GenLine μ A B AB C AC BC xDE ADEx BDEx
        CDEx ACDEx BCDEx (idx t)) j (funVal j) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hcont : Continuous fun p : (MooreInterval 1 × MooreInterval 3) × MooreInterval 4 ↦
      if (p.1.2 : ℝ) ≤ c then f₁ p else f₂ p :=
    Continuous.if_le hf₁ hf₂
      (MooreInterval.continuous_coe.comp (continuous_snd.comp continuous_fst)) continuous_const
      fun p hp ↦ (hle p.1.1 hp.le p.2).symm.trans (hge p.1.1 hp.ge p.2)
  refine hcont.congr fun p ↦ ?_
  change (if (p.1.2 : ℝ) ≤ c then f₁ p else f₂ p) =
    (HasAmbientSpace.val (Y := perm3GenLine μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx)
      (idx p.1.1) (funVal p.1.1) p.1.2) p.2
  rw [val_perm3Gen_eval]
  split_ifs with hk
  · exact (hle p.1.1 hk p.2).symm
  · exact (hge p.1.1 (le_of_not_ge hk) p.2).symm

private def perm4HalfAlpha :
    MoorePathP 1
      (fun j ↦ perm3GenLine μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx
        (MooreInterval.inl 1 1 j))
      (perm4HalfAlphaFun ABCD h (MooreInterval.zero 1))
      (perm4HalfAlphaFun ABCD h (MooreInterval.last 1)) where
  toFun := perm4HalfAlphaFun ABCD h
  continuous_ambient :=
    continuous_perm4Half_piece (MooreInterval.inl 1 1) (perm4HalfAlphaFun ABCD h) 2
      (continuous_mulDeriv_comp μ A
        (fun q : MooreInterval 1 × MooreInterval 3 ↦ BCD q.1 (MooreInterval.leftProj 2 1 q.2))
        (fun _ ↦ E) (fun q ↦ ABCD q.1 (MooreInterval.leftProj 2 1 q.2)) (fun _ ↦ AE)
        ((continuous_eval_mooreCubePath BCD).comp
          (continuous_fst.prodMk ((MooreInterval.continuous_leftProj 2 1).comp continuous_snd)))
        continuous_const
        ((continuous_eval_perm2Gen ABCD).comp
          (((continuous_fst.comp continuous_fst).prodMk
            ((MooreInterval.continuous_leftProj 2 1).comp
              (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
        ((map_continuous AE).comp continuous_snd))
      (continuous_mulDeriv_comp μ A
        (fun q : MooreInterval 1 × MooreInterval 3 ↦ CD q.1)
        (fun q ↦ BE (MooreInterval.rightProj 2 1 q.2))
        (fun q ↦ ACD q.1) (fun q ↦ ABE (MooreInterval.rightProj 2 1 q.2))
        ((map_continuous CD).comp continuous_fst)
        ((map_continuous BE).comp ((MooreInterval.continuous_rightProj 2 1).comp continuous_snd))
        ((continuous_eval_mooreCubePath ACD).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        ((continuous_eval_mooreCubePath ABE).comp
          (((MooreInterval.continuous_rightProj 2 1).comp
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
      (fun j {_} hk l ↦ perm4HalfAlphaFun_le ABCD h j hk l)
      (fun j {_} hk l ↦ perm4HalfAlphaFun_ge ABCD h j hk l)
  source_eq := rfl
  target_eq := rfl

private def perm4HalfBeta :
    MoorePathP 1
      (fun j ↦ perm3GenLine μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx
        (MooreInterval.inr 1 1 j))
      (perm4HalfBetaFun ABCE h (MooreInterval.zero 1))
      (perm4HalfBetaFun ABCE h (MooreInterval.last 1)) where
  toFun := perm4HalfBetaFun ABCE h
  continuous_ambient :=
    continuous_perm4Half_piece (MooreInterval.inr 1 1) (perm4HalfBetaFun ABCE h) 1
      (continuous_mulDeriv_comp μ A
        (fun q : MooreInterval 1 × MooreInterval 3 ↦ BD (MooreInterval.leftProj 1 2 q.2))
        (fun q ↦ CE q.1) (fun q ↦ ABD (MooreInterval.leftProj 1 2 q.2)) (fun q ↦ ACE q.1)
        ((map_continuous BD).comp ((MooreInterval.continuous_leftProj 1 2).comp continuous_snd))
        ((map_continuous CE).comp continuous_fst)
        ((continuous_eval_mooreCubePath ABD).comp
          (((MooreInterval.continuous_leftProj 1 2).comp
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
        ((continuous_eval_mooreCubePath ACE).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
      (continuous_mulDeriv_comp μ A
        (fun _ : MooreInterval 1 × MooreInterval 3 ↦ D)
        (fun q ↦ BCE q.1 (MooreInterval.rightProj 1 2 q.2))
        (fun _ ↦ AD) (fun q ↦ ABCE q.1 (MooreInterval.rightProj 1 2 q.2))
        continuous_const
        ((continuous_eval_mooreCubePath BCE).comp
          (continuous_fst.prodMk ((MooreInterval.continuous_rightProj 1 2).comp continuous_snd)))
        ((map_continuous AD).comp continuous_snd)
        ((continuous_eval_perm2Gen ABCE).comp
          (((continuous_fst.comp continuous_fst).prodMk
            ((MooreInterval.continuous_rightProj 1 2).comp
              (continuous_snd.comp continuous_fst))).prodMk continuous_snd)))
      (fun j {_} hk l ↦ perm4HalfBetaFun_le ABCE h j hk l)
      (fun j {_} hk l ↦ perm4HalfBetaFun_ge ABCE h j hk l)
  source_eq := rfl
  target_eq := rfl

private def perm4Half :
    Perm3Gen X μ A B AB C AC BC ABC xDE ADEx BDEx ABDEx CDEx ACDEx BCDEx :=
  MoorePathP.compOver (n := 1) (m := 1) (E := C(MooreInterval 3, C(MooreInterval 4, X)))
    (perm3GenLine μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx)
    (perm4HalfAlpha ABCD h) (perm4HalfBeta ABCE h)
    (by ext k l; rw [val_perm3Gen_eval, val_perm3Gen_eval]; exact perm4Half_source_eq ABCD h k l)
    (by ext k l; rw [val_perm3Gen_eval, val_perm3Gen_eval]; exact perm4Half_seam_eq ABCD ABCE h k l)
    (by ext k l; rw [val_perm3Gen_eval, val_perm3Gen_eval]; exact perm4Half_target_eq ABCE h k l)

private theorem perm4Half_eval_of_le {j : MooreInterval 2} (hj : (j : ℝ) ≤ (1 : ℝ))
    (k : MooreInterval 3) (l : MooreInterval 4) :
    perm4Half ABCD ABCE h j k l =
      if (k : ℝ) ≤ (2 : ℝ) then
        mulDeriv μ A (BCD (MooreInterval.leftProj 1 1 j) (MooreInterval.leftProj 2 1 k)) E
          (ABCD (MooreInterval.leftProj 1 1 j) (MooreInterval.leftProj 2 1 k)) AE l
      else
        mulDeriv μ A (CD (MooreInterval.leftProj 1 1 j)) (BE (MooreInterval.rightProj 2 1 k))
          (ACD (MooreInterval.leftProj 1 1 j)) (ABE (MooreInterval.rightProj 2 1 k)) l := by
  rw [← val_perm3Gen_eval (nB := 1) (nC := 1) (nD := 2)
    μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx j _ k l, ← MoorePathP.ambientMap_apply]
  dsimp only [perm4Half]
  rw [MoorePathP.ambientMap_compOver_of_le (n := 1) (m := 1) _ _ _ _ _ _ (by simpa using hj),
    MoorePathP.ambientMap_apply]
  change (HasAmbientSpace.val (Y := perm3GenLine (nB := 1) (nC := 1) (nD := 2)
    μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx) _ _ k) l = _
  rw [val_perm3Gen_eval (nB := 1) (nC := 1) (nD := 2)]
  split_ifs with hk
  · exact perm4HalfAlphaFun_le ABCD h _ hk l
  · exact perm4HalfAlphaFun_ge ABCD h _ (le_of_not_ge hk) l

private theorem perm4Half_eval_of_ge {j : MooreInterval 2} (hj : (1 : ℝ) ≤ (j : ℝ))
    (k : MooreInterval 3) (l : MooreInterval 4) :
    perm4Half ABCD ABCE h j k l =
      if (k : ℝ) ≤ (1 : ℝ) then
        mulDeriv μ A (BD (MooreInterval.leftProj 1 2 k)) (CE (MooreInterval.rightProj 1 1 j))
          (ABD (MooreInterval.leftProj 1 2 k)) (ACE (MooreInterval.rightProj 1 1 j)) l
      else
        mulDeriv μ A D (BCE (MooreInterval.rightProj 1 1 j) (MooreInterval.rightProj 1 2 k))
          AD (ABCE (MooreInterval.rightProj 1 1 j) (MooreInterval.rightProj 1 2 k)) l := by
  rw [← val_perm3Gen_eval (nB := 1) (nC := 1) (nD := 2)
    μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx j _ k l, ← MoorePathP.ambientMap_apply]
  dsimp only [perm4Half]
  rw [MoorePathP.ambientMap_compOver_of_ge (n := 1) (m := 1) _ _ _ _ _ _ (by simpa using hj),
    MoorePathP.ambientMap_apply]
  change (HasAmbientSpace.val (Y := perm3GenLine (nB := 1) (nC := 1) (nD := 2)
    μ A B AB C AC BC xDE ADEx BDEx CDEx ACDEx BCDEx) _ _ k) l = _
  rw [val_perm3Gen_eval (nB := 1) (nC := 1) (nD := 2)]
  split_ifs with hk
  · exact perm4HalfBetaFun_le ABCE h _ hk l
  · exact perm4HalfBetaFun_ge ABCE h _ (le_of_not_ge hk) l

end Perm4HalfSection

public noncomputable section

section Perm4DefSection

variable {X : Type u} [TopologicalSpace X] (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
  (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
  (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
  (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D) (ACD : Perm2 X μ A C AC D AD CD)
  (BCD : Perm2 X μ B C BC D BD CD) (ABCD : Perm3 X μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD)
  (E : X) (AE : Perm1 X μ A E) (BE : Perm1 X μ B E) (ABE : Perm2 X μ A B AB E AE BE)
  (CE : Perm1 X μ C E) (ACE : Perm2 X μ A C AC E AE CE) (BCE : Perm2 X μ B C BC E BE CE)
  (ABCE : Perm3 X μ A B AB C AC BC ABC E AE BE ABE CE ACE BCE)
  (DE : Perm1 X μ D E) (ADE : Perm2 X μ A D AD E AE DE) (BDE : Perm2 X μ B D BD E BE DE)
  (ABDE : Perm3 X μ A B AB D AD BD ABD E AE BE ABE DE ADE BDE)
  (CDE : Perm2 X μ C D CD E CE DE) (ACDE : Perm3 X μ A C AC D AD CD ACD E AE CE ACE DE ADE CDE)
  (BCDE : Perm3 X μ B C BC D BD CD BCD E BE CE BCE DE BDE CDE)

/-- Fiber family of the 5-permutahedron coherence `Perm4` (`main.tex`, lines 727–738):
at each `i : MooreInterval 1`, this is `Perm3Gen` applied to `(A, B, C, DE i)`. -/
abbrev perm4Line (i : MooreInterval 1) : Type u :=
  Perm3Gen X μ A B AB C AC BC ABC (DE i) (ADE i) (BDE i) (ABDE i) (CDE i) (ACDE i) (BCDE i)

omit ABC ABCD ABCE in
private theorem perm4LHSData :
    Perm4HalfData μ A B AB C AC BC D AD BD ABD CD ACD BCD E AE BE ABE CE ACE BCE
      (DE (MooreInterval.zero 1)) (ADE (MooreInterval.zero 1)) (BDE (MooreInterval.zero 1))
      (ABDE (MooreInterval.zero 1)) (CDE (MooreInterval.zero 1)) (ACDE (MooreInterval.zero 1))
      (BCDE (MooreInterval.zero 1)) where
  hxDE := DE.apply_zero.symm
  hADEx t := by rw [ADE.apply_zero, perm2LHS_apply]
  hBDEx t := by rw [BDE.apply_zero, perm2LHS_apply]
  hABDEx_le hj k := by rw [ABDE.apply_zero, perm3LHS_apply_of_le μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hABDEx_ge hj k := by rw [ABDE.apply_zero, perm3LHS_apply_of_ge μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hCDEx j := by rw [CDE.apply_zero, perm2LHS_apply]
  hACDEx_le hj k := by rw [ACDE.apply_zero, perm3LHS_apply_of_le μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hACDEx_ge hj k := by rw [ACDE.apply_zero, perm3LHS_apply_of_ge μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hBCDEx_le hj k := by rw [BCDE.apply_zero, perm3LHS_apply_of_le μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hBCDEx_ge hj k := by rw [BCDE.apply_zero, perm3LHS_apply_of_ge μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]

omit ABC ABCD ABCE in
private theorem perm4RHSData :
    Perm4HalfData μ A B AB C AC BC E AE BE ABE CE ACE BCE D AD BD ABD CD ACD BCD
      (DE (MooreInterval.last 1)) (ADE (MooreInterval.last 1)) (BDE (MooreInterval.last 1))
      (ABDE (MooreInterval.last 1)) (CDE (MooreInterval.last 1)) (ACDE (MooreInterval.last 1))
      (BCDE (MooreInterval.last 1)) where
  hxDE := DE.apply_last.symm
  hADEx t := by rw [ADE.apply_last, perm2RHS_apply]
  hBDEx t := by rw [BDE.apply_last, perm2RHS_apply]
  hABDEx_le hj k := by rw [ABDE.apply_last, perm3RHS_apply_of_le μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hABDEx_ge hj k := by rw [ABDE.apply_last, perm3RHS_apply_of_ge μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hCDEx j := by rw [CDE.apply_last, perm2RHS_apply]
  hACDEx_le hj k := by rw [ACDE.apply_last, perm3RHS_apply_of_le μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hACDEx_ge hj k := by rw [ACDE.apply_last, perm3RHS_apply_of_ge μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hBCDEx_le hj k := by rw [BCDE.apply_last, perm3RHS_apply_of_le μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  hBCDEx_ge hj k := by rw [BCDE.apply_last, perm3RHS_apply_of_ge μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]

/-- Left endpoint of the 5-permutahedron coherence `Perm4` at `i = 0` (`main.tex`,
lines 739–742). -/
def perm4LHS :
    perm4Line μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD E AE BE ABE CE ACE BCE
      DE ADE BDE ABDE CDE ACDE BCDE (MooreInterval.zero 1) :=
  perm4Half ABCD ABCE (perm4LHSData μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- Right endpoint of the 5-permutahedron coherence `Perm4` at `i = 1` (`main.tex`,
lines 743–746). -/
def perm4RHS :
    perm4Line μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD E AE BE ABE CE ACE BCE
      DE ADE BDE ABDE CDE ACDE BCDE (MooreInterval.last 1) :=
  perm4Half ABCE ABCD (perm4RHSData μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- First-half (`j ≤ 1`) evaluation of `perm4LHS` (`main.tex`, lines 739–740). -/
theorem perm4LHS_apply_of_le {j : MooreInterval 2} (hj : (j : ℝ) ≤ (1 : ℝ))
    (k : MooreInterval 3) (l : MooreInterval 4) :
    perm4LHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD ABCD E AE BE ABE CE ACE BCE ABCE
        DE ADE BDE ABDE CDE ACDE BCDE j k l =
      if (k : ℝ) ≤ (2 : ℝ) then
        mulDeriv μ A (BCD (MooreInterval.leftProj 1 1 j) (MooreInterval.leftProj 2 1 k)) E
          (ABCD (MooreInterval.leftProj 1 1 j) (MooreInterval.leftProj 2 1 k)) AE l
      else
        mulDeriv μ A (CD (MooreInterval.leftProj 1 1 j)) (BE (MooreInterval.rightProj 2 1 k))
          (ACD (MooreInterval.leftProj 1 1 j)) (ABE (MooreInterval.rightProj 2 1 k)) l :=
  perm4Half_eval_of_le ABCD ABCE _ hj k l

/-- Second-half (`1 ≤ j`) evaluation of `perm4LHS` (`main.tex`, lines 741–742). -/
theorem perm4LHS_apply_of_ge {j : MooreInterval 2} (hj : (1 : ℝ) ≤ (j : ℝ))
    (k : MooreInterval 3) (l : MooreInterval 4) :
    perm4LHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD ABCD E AE BE ABE CE ACE BCE ABCE
        DE ADE BDE ABDE CDE ACDE BCDE j k l =
      if (k : ℝ) ≤ (1 : ℝ) then
        mulDeriv μ A (BD (MooreInterval.leftProj 1 2 k)) (CE (MooreInterval.rightProj 1 1 j))
          (ABD (MooreInterval.leftProj 1 2 k)) (ACE (MooreInterval.rightProj 1 1 j)) l
      else
        mulDeriv μ A D (BCE (MooreInterval.rightProj 1 1 j) (MooreInterval.rightProj 1 2 k))
          AD (ABCE (MooreInterval.rightProj 1 1 j) (MooreInterval.rightProj 1 2 k)) l :=
  perm4Half_eval_of_ge ABCD ABCE _ hj k l

/-- First-half (`j ≤ 1`) evaluation of `perm4RHS` (`main.tex`, lines 743–744). -/
theorem perm4RHS_apply_of_le {j : MooreInterval 2} (hj : (j : ℝ) ≤ (1 : ℝ))
    (k : MooreInterval 3) (l : MooreInterval 4) :
    perm4RHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD ABCD E AE BE ABE CE ACE BCE ABCE
        DE ADE BDE ABDE CDE ACDE BCDE j k l =
      if (k : ℝ) ≤ (2 : ℝ) then
        mulDeriv μ A (BCE (MooreInterval.leftProj 1 1 j) (MooreInterval.leftProj 2 1 k)) D
          (ABCE (MooreInterval.leftProj 1 1 j) (MooreInterval.leftProj 2 1 k)) AD l
      else
        mulDeriv μ A (CE (MooreInterval.leftProj 1 1 j)) (BD (MooreInterval.rightProj 2 1 k))
          (ACE (MooreInterval.leftProj 1 1 j)) (ABD (MooreInterval.rightProj 2 1 k)) l :=
  perm4Half_eval_of_le ABCE ABCD _ hj k l

/-- Second-half (`1 ≤ j`) evaluation of `perm4RHS` (`main.tex`, lines 745–746). -/
theorem perm4RHS_apply_of_ge {j : MooreInterval 2} (hj : (1 : ℝ) ≤ (j : ℝ))
    (k : MooreInterval 3) (l : MooreInterval 4) :
    perm4RHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD ABCD E AE BE ABE CE ACE BCE ABCE
        DE ADE BDE ABDE CDE ACDE BCDE j k l =
      if (k : ℝ) ≤ (1 : ℝ) then
        mulDeriv μ A (BE (MooreInterval.leftProj 1 2 k)) (CD (MooreInterval.rightProj 1 1 j))
          (ABE (MooreInterval.leftProj 1 2 k)) (ACD (MooreInterval.rightProj 1 1 j)) l
      else
        mulDeriv μ A E (BCD (MooreInterval.rightProj 1 1 j) (MooreInterval.rightProj 1 2 k))
          AE (ABCD (MooreInterval.rightProj 1 1 j) (MooreInterval.rightProj 1 2 k)) l :=
  perm4Half_eval_of_ge ABCE ABCD _ hj k l

end Perm4DefSection

/-- Level 4 of the permutahedral coherence hierarchy (the 5-permutahedron, `main.tex`,
lines 719–747): `(Perm X μ)₄ A B AB ... BCDE`. -/
abbrev Perm4 (X : Type u) [TopologicalSpace X] (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D) (ACD : Perm2 X μ A C AC D AD CD)
    (BCD : Perm2 X μ B C BC D BD CD) (ABCD : Perm3 X μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD)
    (E : X) (AE : Perm1 X μ A E) (BE : Perm1 X μ B E) (ABE : Perm2 X μ A B AB E AE BE)
    (CE : Perm1 X μ C E) (ACE : Perm2 X μ A C AC E AE CE) (BCE : Perm2 X μ B C BC E BE CE)
    (ABCE : Perm3 X μ A B AB C AC BC ABC E AE BE ABE CE ACE BCE)
    (DE : Perm1 X μ D E) (ADE : Perm2 X μ A D AD E AE DE) (BDE : Perm2 X μ B D BD E BE DE)
    (ABDE : Perm3 X μ A B AB D AD BD ABD E AE BE ABE DE ADE BDE)
    (CDE : Perm2 X μ C D CD E CE DE) (ACDE : Perm3 X μ A C AC D AD CD ACD E AE CE ACE DE ADE CDE)
    (BCDE : Perm3 X μ B C BC D BD CD BCD E BE CE BCE DE BDE CDE) : Type u :=
  MoorePathP 1
    (perm4Line μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD E AE BE ABE CE ACE BCE
      DE ADE BDE ABDE CDE ACDE BCDE)
    (perm4LHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD ABCD E AE BE ABE CE ACE BCE ABCE
      DE ADE BDE ABDE CDE ACDE BCDE)
    (perm4RHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD ABCD E AE BE ABE CE ACE BCE ABCE
      DE ADE BDE ABDE CDE ACDE BCDE)

end

end Papers.arxiv_2407_10891
