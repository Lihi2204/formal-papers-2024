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

public import Papers.arxiv_2407_10891.MoorePathP

/-!
# Permutahedral Coherence Relations `Perm₀`–`Perm₃` and Dependent Associativity

Formalizes the first four levels `Perm0`, `Perm1`, `Perm2`, `Perm3` of the permutahedral
coherence relations, the dependent multiplication `mulDeriv` (`μ'`) and its strict dependent
associativity `mulDeriv_assoc`, and generalized length-indexed slice helpers (`Perm2Gen`,
`perm3GenLine`, `perm3GenHalf`, `Perm3Gen`) reused for the 5-permutahedron `Perm4` in
`PermFive.lean`, from the Interlude and Part II of Kolomatskaia, *You Wouldn't Permutahedron*
(`arXiv:2407.10891`).

## Main declarations

* `Perm0`, `Perm1`, `Perm2`, `Perm3`: explicit permutahedral coherence types at levels 0–3.
* `Perm2Gen`, `perm3GenHalf`, `Perm3Gen`: generalized length-indexed coherence types and boundary
  constructions reused for `Perm4`.
* `mulDeriv`, `mulDerivOver`, `mulDeriv_assoc_apply`, `mulDeriv_assoc`: dependent multiplication
  `μ'` and its strict dependent associativity (note: `main.tex` line 757 prints `(μ' B C)` as a
  typographical prime for `(μ B C)`, expanded as `μ (μ B C) (AD i)` on line 762).
* `castLength`, `ambientMap_castLength_apply`: length-casting for `MoorePathP`.
* `perm3LHS_apply_inl`, `perm3LHS_apply_inr`, `perm3RHS_apply_inl`, `perm3RHS_apply_inr`:
  explicit boundary evaluation formulas for the 4-permutahedron.

## Source correspondence

* Interlude (`main.tex`, lines 601–614) & Part II (`main.tex`, lines 628–660, 686–718, 752–764):
  `Perm0`, `Perm1`, `mulDeriv`, `Perm2`, `Perm3`, `mulDeriv_assoc`.

## Formalization Notes

* Part II (`main.tex`, line 757): typographical prime `(μ' B C)` for `(μ B C)` on the RHS of
  strict dependent associativity (expanded on line 762 as `μ (μ B C) (AD i)`).
-/

namespace Papers.arxiv_2407_10891

public noncomputable section

open scoped Topology

universe u v

/-! ### Continuity helper for families of concatenated dependent Moore paths -/

section ContinuityHelpers

variable {Z : Type v} [TopologicalSpace Z] {E : Type u} [TopologicalSpace E]

/-- Uncurried joint continuity of `MoorePathP.compOver` evaluation. -/
theorem continuous_ambientMap_compOver_uncurry {n m : ℕ}
    (Y : Z → MooreInterval (n + m) → Type u)
    [∀ z, HasAmbientSpace (MooreInterval (n + m)) (Y z) E]
    {a : ∀ z, Y z (MooreInterval.zero (n + m))}
    {c : ∀ z, Y z (MooreInterval.last (n + m))}
    {a₀ : ∀ z, Y z (MooreInterval.inl n m (MooreInterval.zero n))}
    {b₀ : ∀ z, Y z (MooreInterval.inl n m (MooreInterval.last n))}
    {b₁ : ∀ z, Y z (MooreInterval.inr n m (MooreInterval.zero m))}
    {c₁ : ∀ z, Y z (MooreInterval.inr n m (MooreInterval.last m))}
    (α : ∀ z, MoorePathP n (fun t ↦ Y z (MooreInterval.inl n m t)) (a₀ z) (b₀ z))
    (β : ∀ z, MoorePathP m (fun t ↦ Y z (MooreInterval.inr n m t)) (b₁ z) (c₁ z))
    (ha : ∀ z, HasAmbientSpace.val _ (a₀ z) = HasAmbientSpace.val _ (a z))
    (hseam : ∀ z, HasAmbientSpace.val _ (b₀ z) = HasAmbientSpace.val _ (b₁ z))
    (hc : ∀ z, HasAmbientSpace.val _ (c₁ z) = HasAmbientSpace.val _ (c z))
    (hα : Continuous fun p : Z × MooreInterval n ↦ (α p.1).ambientMap p.2)
    (hβ : Continuous fun p : Z × MooreInterval m ↦ (β p.1).ambientMap p.2) :
    Continuous fun p : Z × MooreInterval (n + m) ↦
      (MoorePathP.compOver (Y p.1) (α p.1) (β p.1)
        (ha p.1) (hseam p.1) (hc p.1)).ambientMap p.2 := by
  have heq : (fun p : Z × MooreInterval (n + m) ↦
      (MoorePathP.compOver (Y p.1) (α p.1) (β p.1) (ha p.1) (hseam p.1) (hc p.1)).ambientMap p.2) =
      fun p : Z × MooreInterval (n + m) ↦
        if (p.2 : ℝ) ≤ (n : ℝ) then (α p.1).ambientMap (MooreInterval.leftProj n m p.2)
        else (β p.1).ambientMap (MooreInterval.rightProj n m p.2) := by
    funext p
    exact MoorePathP.ambientMap_compOver_apply (Y p.1) (α p.1) (β p.1)
      (ha p.1) (hseam p.1) (hc p.1) p.2
  rw [heq]
  refine Continuous.if_le
    (hα.comp (continuous_fst.prodMk ((MooreInterval.continuous_leftProj n m).comp continuous_snd)))
    (hβ.comp (continuous_fst.prodMk ((MooreInterval.continuous_rightProj n m).comp continuous_snd)))
    (MooreInterval.continuous_coe.comp continuous_snd) continuous_const fun p hp ↦ ?_
  have hpn : (p.2 : ℝ) = (n : ℝ) := hp
  rw [MooreInterval.leftProj_of_ge hpn.ge, MooreInterval.rightProj_of_le hpn.le,
    MoorePathP.ambientMap_apply, MoorePathP.ambientMap_apply,
    MoorePathP.apply_last, MoorePathP.apply_zero]
  exact hseam p.1

/-- Joint continuity of the ambient trace of a continuously varying `MoorePathP.compOver` family. -/
theorem continuous_ambientMap_compOver {n m : ℕ}
    (Y : Z → MooreInterval (n + m) → Type u)
    [∀ z, HasAmbientSpace (MooreInterval (n + m)) (Y z) E]
    {a : ∀ z, Y z (MooreInterval.zero (n + m))}
    {c : ∀ z, Y z (MooreInterval.last (n + m))}
    {a₀ : ∀ z, Y z (MooreInterval.inl n m (MooreInterval.zero n))}
    {b₀ : ∀ z, Y z (MooreInterval.inl n m (MooreInterval.last n))}
    {b₁ : ∀ z, Y z (MooreInterval.inr n m (MooreInterval.zero m))}
    {c₁ : ∀ z, Y z (MooreInterval.inr n m (MooreInterval.last m))}
    (α : ∀ z, MoorePathP n (fun t ↦ Y z (MooreInterval.inl n m t)) (a₀ z) (b₀ z))
    (β : ∀ z, MoorePathP m (fun t ↦ Y z (MooreInterval.inr n m t)) (b₁ z) (c₁ z))
    (ha : ∀ z, HasAmbientSpace.val _ (a₀ z) = HasAmbientSpace.val _ (a z))
    (hseam : ∀ z, HasAmbientSpace.val _ (b₀ z) = HasAmbientSpace.val _ (b₁ z))
    (hc : ∀ z, HasAmbientSpace.val _ (c₁ z) = HasAmbientSpace.val _ (c z))
    (hα : Continuous fun p : Z × MooreInterval n ↦ (α p.1).ambientMap p.2)
    (hβ : Continuous fun p : Z × MooreInterval m ↦ (β p.1).ambientMap p.2) :
    Continuous fun z ↦
      (MoorePathP.compOver (Y z) (α z) (β z) (ha z) (hseam z) (hc z)).ambientMap :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_ambientMap_compOver_uncurry Y α β ha hseam hc hα hβ)

/-- Joint continuity of double evaluation `(i, j) ↦ α i j` for a dependent Moore path into a
family of cubical Moore paths. -/
theorem continuous_eval_mooreCubePath {n m : ℕ} {X : Type u} [TopologicalSpace X]
    {lhs rhs : MooreInterval n → X}
    {a : MooreCubePath m X (lhs (MooreInterval.zero n)) (rhs (MooreInterval.zero n))}
    {b : MooreCubePath m X (lhs (MooreInterval.last n)) (rhs (MooreInterval.last n))}
    (α : MoorePathP n (fun i ↦ MooreCubePath m X (lhs i) (rhs i)) a b) :
    Continuous fun p : MooreInterval n × MooreInterval m ↦ α p.1 p.2 := by
  have heq : (fun p : MooreInterval n × MooreInterval m ↦ α p.1 p.2) =
      fun p ↦ α.ambientMap p.1 p.2 := by
    funext p
    rw [MoorePathP.ambientMap_apply, HasAmbientSpace.val_mooreCubePath,
      MooreCubePath.toContinuousMap_apply]
  rw [heq]
  exact (ContinuousEval.continuous_eval (F := C(MooreInterval m, X))).comp
    (α.ambientMap.continuous.prodMap continuous_id)

end ContinuityHelpers

/-! ### Levels `Perm0`, `Perm1`, and dependent multiplication `mulDeriv` (`μ'`) -/

/-- Level 0 of the permutahedral coherence hierarchy: `(Perm X μ)₀ ≡ X`. -/
abbrev Perm0 (X : Type u) : Type u := X

/-- Level 1 of the permutahedral coherence hierarchy:
`(Perm X μ)₁ A B ≡ Path₁ X (μ A B) (μ B A)`. -/
abbrev Perm1 (X : Type u) [TopologicalSpace X] (μ : X → X → X) (A B : X) : Type u :=
  MooreCubePath 1 X (μ A B) (μ B A)

section Perm01AndMulDeriv

variable {X : Type u} [TopologicalSpace X] {Z : Type v} [TopologicalSpace Z]

/-- Dependent multiplication `μ' B AB C AC` of cubical Moore paths under a strictly associative
multiplication `μ`:
`μ' B AB C AC = (λ i. μ (AB i) C) · (λ i. μ B (AC i))` (`main.tex`, line 645). -/
def mulDeriv {n m : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B C : X)
    (AB : MooreCubePath n X (μ A B) (μ B A)) (AC : MooreCubePath m X (μ A C) (μ C A)) :
    MooreCubePath (n + m) X (μ A (μ B C)) (μ (μ B C) A) :=
  (MooreCubePath.cast rfl (IsStrictlyAssociativeMul.assoc A B C)
      (IsStrictlyAssociativeMul.assoc B A C)
      (MooreCubePath.whiskerRight μ IsStrictlyAssociativeMul.continuous_uncurry AB C)).comp
    (MooreCubePath.cast rfl rfl (IsStrictlyAssociativeMul.assoc B C A).symm
      (MooreCubePath.whiskerLeft μ IsStrictlyAssociativeMul.continuous_uncurry B AC))

theorem mulDeriv_def {n m : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B C : X)
    (AB : MooreCubePath n X (μ A B) (μ B A)) (AC : MooreCubePath m X (μ A C) (μ C A))
    (t : MooreInterval (n + m)) :
    mulDeriv μ A B C AB AC t =
      if (t : ℝ) ≤ (n : ℝ) then μ (AB (MooreInterval.leftProj n m t)) C
      else μ B (AC (MooreInterval.rightProj n m t)) := by
  change ((MooreCubePath.cast rfl _ _ _).comp (MooreCubePath.cast rfl _ _ _)) t = _
  rw [MooreCubePath.comp_def]
  split_ifs
  · rw [MooreCubePath.cast_apply, MooreCubePath.whiskerRight_apply]
    congr 2; apply MooreInterval.ext; simp
  · rw [MooreCubePath.cast_apply, MooreCubePath.whiskerLeft_apply]
    congr 2; apply MooreInterval.ext; simp

theorem mulDeriv_apply_of_le {n m : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B C : X)
    (AB : MooreCubePath n X (μ A B) (μ B A)) (AC : MooreCubePath m X (μ A C) (μ C A))
    {t : MooreInterval (n + m)} (ht : (t : ℝ) ≤ (n : ℝ)) :
    mulDeriv μ A B C AB AC t = μ (AB (MooreInterval.leftProj n m t)) C := by
  rw [mulDeriv_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

theorem mulDeriv_apply_of_ge {n m : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B C : X)
    (AB : MooreCubePath n X (μ A B) (μ B A)) (AC : MooreCubePath m X (μ A C) (μ C A))
    {t : MooreInterval (n + m)} (ht : (n : ℝ) ≤ (t : ℝ)) :
    mulDeriv μ A B C AB AC t = μ B (AC (MooreInterval.rightProj n m t)) := by
  rw [mulDeriv_def]
  split_ifs with h
  · rw [MooreInterval.leftProj_of_ge ht, MooreInterval.rightProj_of_le h,
      MooreCubePath.apply_last, MooreCubePath.apply_zero]
    exact IsStrictlyAssociativeMul.assoc B A C
  · rfl

@[simp, grind =] theorem mulDeriv_apply_inl {n m : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (A B C : X)
    (AB : MooreCubePath n X (μ A B) (μ B A)) (AC : MooreCubePath m X (μ A C) (μ C A))
    (t : MooreInterval n) :
    mulDeriv μ A B C AB AC (MooreInterval.inl n m t) = μ (AB t) C := by
  rw [mulDeriv_apply_of_le μ A B C AB AC (by simpa using t.le_natCast), MooreInterval.leftProj_inl]

@[simp, grind =] theorem mulDeriv_apply_inr {n m : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (A B C : X)
    (AB : MooreCubePath n X (μ A B) (μ B A)) (AC : MooreCubePath m X (μ A C) (μ C A))
    (t : MooreInterval m) :
    mulDeriv μ A B C AB AC (MooreInterval.inr n m t) = μ B (AC t) := by
  have ht : (n : ℝ) ≤ (MooreInterval.inr n m t : ℝ) := by simp [t.nonneg]
  rw [mulDeriv_apply_of_ge μ A B C AB AC ht, MooreInterval.rightProj_inr]

/-- Joint continuity of `mulDeriv` for continuously varying families `B, C, AB, AC` evaluated on
`Z × MooreInterval (n + m)`. -/
theorem continuous_mulDeriv_comp {n m : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A : X)
    (B C : Z → X)
    (AB : ∀ z, MooreCubePath n X (μ A (B z)) (μ (B z) A))
    (AC : ∀ z, MooreCubePath m X (μ A (C z)) (μ (C z) A))
    (hB : Continuous B) (hC : Continuous C)
    (hAB : Continuous fun p : Z × MooreInterval n ↦ AB p.1 p.2)
    (hAC : Continuous fun p : Z × MooreInterval m ↦ AC p.1 p.2) :
    Continuous fun p : Z × MooreInterval (n + m) ↦
      mulDeriv μ A (B p.1) (C p.1) (AB p.1) (AC p.1) p.2 := by
  have heq : (fun p : Z × MooreInterval (n + m) ↦
      mulDeriv μ A (B p.1) (C p.1) (AB p.1) (AC p.1) p.2) =
      fun p : Z × MooreInterval (n + m) ↦
        if (p.2 : ℝ) ≤ (n : ℝ) then
          Function.uncurry μ (AB p.1 (MooreInterval.leftProj n m p.2), C p.1)
        else
          Function.uncurry μ (B p.1, AC p.1 (MooreInterval.rightProj n m p.2)) := by
    funext p; exact mulDeriv_def μ A (B p.1) (C p.1) (AB p.1) (AC p.1) p.2
  rw [heq]
  have h1 : Continuous fun p : Z × MooreInterval (n + m) ↦
      Function.uncurry μ (AB p.1 (MooreInterval.leftProj n m p.2), C p.1) :=
    IsStrictlyAssociativeMul.continuous_uncurry.comp
      ((hAB.comp (continuous_fst.prodMk
        ((MooreInterval.continuous_leftProj n m).comp continuous_snd))).prodMk
        (hC.comp continuous_fst))
  have h2 : Continuous fun p : Z × MooreInterval (n + m) ↦
      Function.uncurry μ (B p.1, AC p.1 (MooreInterval.rightProj n m p.2)) :=
    IsStrictlyAssociativeMul.continuous_uncurry.comp
      ((hB.comp continuous_fst).prodMk
        (hAC.comp (continuous_fst.prodMk
          ((MooreInterval.continuous_rightProj n m).comp continuous_snd))))
  refine Continuous.if_le h1 h2 (MooreInterval.continuous_coe.comp continuous_snd) continuous_const
    fun p hp ↦ ?_
  have hpn : (p.2 : ℝ) = (n : ℝ) := hp
  rw [MooreInterval.leftProj_of_ge hpn.ge, MooreInterval.rightProj_of_le hpn.le]
  change μ (AB p.1 (MooreInterval.last n)) (C p.1) = μ (B p.1) (AC p.1 (MooreInterval.zero m))
  rw [MooreCubePath.apply_last, MooreCubePath.apply_zero]
  exact IsStrictlyAssociativeMul.assoc (B p.1) A (C p.1)

/-- Joint continuity of `mulDeriv` as a map into `C(MooreInterval (n + m), X)` for continuously
varying `B, C, AB, AC`. -/
theorem continuous_mulDeriv_toContinuousMap {n m : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (A : X) (B C : Z → X)
    (AB : ∀ z, MooreCubePath n X (μ A (B z)) (μ (B z) A))
    (AC : ∀ z, MooreCubePath m X (μ A (C z)) (μ (C z) A))
    (hB : Continuous B) (hC : Continuous C)
    (hAB : Continuous fun p : Z × MooreInterval n ↦ AB p.1 p.2)
    (hAC : Continuous fun p : Z × MooreInterval m ↦ AC p.1 p.2) :
    Continuous fun z ↦ (mulDeriv μ A (B z) (C z) (AB z) (AC z)).toContinuousMap :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_mulDeriv_comp μ A B C AB AC hB hC hAB hAC)

/-- Joint continuity of `mulDeriv` in `(AB, AC)` for fixed `A, B, C`. -/
@[fun_prop] theorem continuous_mulDeriv {n m : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B C : X) :
    Continuous fun p : MooreCubePath n X (μ A B) (μ B A) × MooreCubePath m X (μ A C) (μ C A) ↦
      mulDeriv μ A B C p.1 p.2 := by
  refine MooreCubePath.continuous_iff.2 ?_
  let Z₀ := MooreCubePath n X (μ A B) (μ B A) × MooreCubePath m X (μ A C) (μ C A)
  exact continuous_mulDeriv_comp μ A (fun _ : Z₀ ↦ B) (fun _ : Z₀ ↦ C)
    (fun p : Z₀ ↦ p.1) (fun p : Z₀ ↦ p.2) continuous_const continuous_const
    (MooreCubePath.continuous_eval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    (MooreCubePath.continuous_eval.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

/-- Casting `mulDeriv μ A B C AB AC` along a length equality `n + m = l` and an endpoint equality
`μ B C = x`. -/
def mulDerivOver {n m l : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B C : X)
    (AB : MooreCubePath n X (μ A B) (μ B A)) (AC : MooreCubePath m X (μ A C) (μ C A))
    (hl : n + m = l) {x : X} (hx : μ B C = x) :
    MooreCubePath l X (μ A x) (μ x A) :=
  MooreCubePath.cast hl (congrArg (μ A) hx) (congrArg (fun y ↦ μ y A) hx)
    (mulDeriv μ A B C AB AC)

@[simp, grind =] theorem mulDerivOver_apply {n m l : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (A B C : X)
    (AB : MooreCubePath n X (μ A B) (μ B A)) (AC : MooreCubePath m X (μ A C) (μ C A))
    (hl : n + m = l) {x : X} (hx : μ B C = x) (t : MooreInterval l) :
    mulDerivOver μ A B C AB AC hl hx t =
      mulDeriv μ A B C AB AC (MooreInterval.castHomeomorph hl.symm t) :=
  MooreCubePath.cast_apply hl _ _ _ t

theorem mulDerivOver_rfl_apply {n m : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B C : X) (AB : MooreCubePath n X (μ A B) (μ B A)) (AC : MooreCubePath m X (μ A C) (μ C A))
    {x : X} (hx : μ B C = x) (t : MooreInterval (n + m)) :
    mulDerivOver μ A B C AB AC rfl hx t = mulDeriv μ A B C AB AC t := by
  rw [mulDerivOver_apply]; congr 1; apply MooreInterval.ext; simp

/-- Joint continuity of `mulDerivOver` evaluated on `Z × MooreInterval l`. -/
theorem continuous_mulDerivOver_comp {n m l : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A : X) (B C x : Z → X)
    (AB : ∀ z, MooreCubePath n X (μ A (B z)) (μ (B z) A))
    (AC : ∀ z, MooreCubePath m X (μ A (C z)) (μ (C z) A))
    (hl : n + m = l) (hx : ∀ z, μ (B z) (C z) = x z)
    (hB : Continuous B) (hC : Continuous C)
    (hAB : Continuous fun p : Z × MooreInterval n ↦ AB p.1 p.2)
    (hAC : Continuous fun p : Z × MooreInterval m ↦ AC p.1 p.2) :
    Continuous fun p : Z × MooreInterval l ↦
      mulDerivOver μ A (B p.1) (C p.1) (AB p.1) (AC p.1) hl (hx p.1) p.2 := by
  simp only [mulDerivOver_apply]
  exact (continuous_mulDeriv_comp μ A B C AB AC hB hC hAB hAC).comp
    (continuous_fst.prodMk ((MooreInterval.castHomeomorph hl.symm).continuous.comp continuous_snd))

/-- Joint continuity of `mulDerivOver` into the ambient mapping space `C(MooreInterval l, X)`. -/
theorem continuous_mulDerivOver_toContinuousMap {n m l : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (A : X) (B C x : Z → X)
    (AB : ∀ z, MooreCubePath n X (μ A (B z)) (μ (B z) A))
    (AC : ∀ z, MooreCubePath m X (μ A (C z)) (μ (C z) A))
    (hl : n + m = l) (hx : ∀ z, μ (B z) (C z) = x z)
    (hB : Continuous B) (hC : Continuous C)
    (hAB : Continuous fun p : Z × MooreInterval n ↦ AB p.1 p.2)
    (hAC : Continuous fun p : Z × MooreInterval m ↦ AC p.1 p.2) :
    Continuous fun z ↦
      (mulDerivOver μ A (B z) (C z) (AB z) (AC z) hl (hx z)).toContinuousMap :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_mulDerivOver_comp μ A B C x AB AC hl hx hB hC hAB hAC)

/-- Pointwise strict dependent associativity of `mulDeriv` (`main.tex`, lines 757–763): at identical
real times `t₁ : MooreInterval ((n + m) + k)` and `t₂ : MooreInterval (n + (m + k))`,
`μ' B AB (μ C D) (μ' C AC D AD) t₂ = μ' (μ B C) (μ' B AB C AC) D AD t₁`.
Note: `main.tex` line 757 prints `(μ' B C)` as a typographical prime for `(μ B C)`, expanded as
`μ (μ B C) (AD i)` on line 762. -/
theorem mulDeriv_assoc_apply {n m k : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B C D : X) (AB : MooreCubePath n X (μ A B) (μ B A))
    (AC : MooreCubePath m X (μ A C) (μ C A)) (AD : MooreCubePath k X (μ A D) (μ D A))
    (t₁ : MooreInterval ((n + m) + k)) (t₂ : MooreInterval (n + (m + k)))
    (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    mulDeriv μ A B (μ C D) AB (mulDeriv μ A C D AC AD) t₂ =
      mulDeriv μ A (μ B C) D (mulDeriv μ A B C AB AC) AD t₁ := by
  rcases le_total (t₂ : ℝ) (n : ℝ) with h1 | h1
  · have h1' : (t₁ : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
      rw [ht]; exact h1.trans (by exact_mod_cast Nat.le_add_right n m)
    have h1_left : (MooreInterval.leftProj (n + m) k t₁ : ℝ) ≤ (n : ℝ) := by
      rw [MooreInterval.coe_leftProj, min_eq_left h1', ht]; exact h1
    rw [mulDeriv_apply_of_le μ A B (μ C D) AB _ h1,
      mulDeriv_apply_of_le μ A (μ B C) D _ AD h1',
      mulDeriv_apply_of_le μ A B C AB AC h1_left,
      IsStrictlyAssociativeMul.assoc (μ := μ)]
    congr 2; apply MooreInterval.ext
    rw [MooreInterval.coe_leftProj, MooreInterval.coe_leftProj, MooreInterval.coe_leftProj,
      min_eq_left h1', ht, min_eq_left h1]
  · rw [mulDeriv_apply_of_ge μ A B (μ C D) AB _ h1]
    rcases le_total (t₁ : ℝ) ((n + m : ℕ) : ℝ) with h2 | h2
    · have h1_left : (n : ℝ) ≤ (MooreInterval.leftProj (n + m) k t₁ : ℝ) := by
        rw [MooreInterval.coe_leftProj, min_eq_left h2, ht]; exact h1
      have hle : (MooreInterval.rightProj n (m + k) t₂ : ℝ) ≤ (m : ℝ) := by
        rw [MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 h1)]
        have h2' : (t₂ : ℝ) ≤ (n : ℝ) + (m : ℝ) := by rw [← ht]; exact_mod_cast h2
        linarith
      rw [mulDeriv_apply_of_le μ A (μ B C) D _ AD h2,
        mulDeriv_apply_of_ge μ A B C AB AC h1_left,
        mulDeriv_apply_of_le μ A C D AC AD hle,
        IsStrictlyAssociativeMul.assoc (μ := μ)]
      congr 3; apply MooreInterval.ext
      rw [MooreInterval.coe_leftProj, MooreInterval.coe_rightProj, MooreInterval.coe_rightProj,
        MooreInterval.coe_leftProj, min_eq_left h2, max_eq_left (sub_nonneg.2 h1), ht,
        min_eq_left (by
          have h2' : (t₂ : ℝ) ≤ (n : ℝ) + (m : ℝ) := by rw [← ht]; exact_mod_cast h2
          linarith), max_eq_left (sub_nonneg.2 h1)]
    · have hge : (m : ℝ) ≤ (MooreInterval.rightProj n (m + k) t₂ : ℝ) := by
        rw [MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 h1)]
        have h2' : (n : ℝ) + (m : ℝ) ≤ (t₂ : ℝ) := by rw [← ht]; exact_mod_cast h2
        linarith
      rw [mulDeriv_apply_of_ge μ A (μ B C) D _ AD h2,
        mulDeriv_apply_of_ge μ A C D AC AD hge,
        IsStrictlyAssociativeMul.assoc (μ := μ)]
      congr 3; apply MooreInterval.ext
      rw [MooreInterval.coe_rightProj, MooreInterval.coe_rightProj, MooreInterval.coe_rightProj,
        max_eq_left (sub_nonneg.2 h1)]
      push_cast; rw [ht, sub_sub]

/-- Strict dependent associativity of `mulDeriv` along `Nat.add_assoc n m k` and
`IsStrictlyAssociativeMul.assoc B C D` (`main.tex`, lines 757–763). -/
theorem mulDeriv_assoc {n m k : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B C D : X) (AB : MooreCubePath n X (μ A B) (μ B A))
    (AC : MooreCubePath m X (μ A C) (μ C A)) (AD : MooreCubePath k X (μ A D) (μ D A)) :
    MooreCubePath.cast (Nat.add_assoc n m k)
        (congrArg (μ A) (IsStrictlyAssociativeMul.assoc (μ := μ) B C D))
        (congrArg (fun x ↦ μ x A) (IsStrictlyAssociativeMul.assoc (μ := μ) B C D))
        (mulDeriv μ A (μ B C) D (mulDeriv μ A B C AB AC) AD) =
      mulDeriv μ A B (μ C D) AB (mulDeriv μ A C D AC AD) := by
  ext t
  rw [MooreCubePath.cast_apply]
  exact (mulDeriv_assoc_apply μ A B C D AB AC AD _ t (MooreInterval.coe_castHomeomorph _ t)).symm

end Perm01AndMulDeriv

/-! ### Length-casting for `MoorePathP` -/

section CastLength

variable {E : Type u} [TopologicalSpace E]

/-- Reindexing a `MoorePathP` along an equality `h : n = m` of interval lengths. -/
def castLength {n m : ℕ} (h : n = m) (Y : MooreInterval m → Type u)
    [HasAmbientSpace (MooreInterval m) Y E]
    {a : Y (MooreInterval.zero m)} {b : Y (MooreInterval.last m)}
    {a' : Y (MooreInterval.castHomeomorph h (MooreInterval.zero n))}
    {b' : Y (MooreInterval.castHomeomorph h (MooreInterval.last n))}
    (α : MoorePathP n (fun t ↦ Y (MooreInterval.castHomeomorph h t)) a' b')
    (ha : HasAmbientSpace.val _ a' = HasAmbientSpace.val _ a)
    (hb : HasAmbientSpace.val _ b' = HasAmbientSpace.val _ b) :
    MoorePathP m Y a b where
  toFun t :=
    (MooreInterval.ext (by simp) :
      MooreInterval.castHomeomorph h (MooreInterval.castHomeomorph h.symm t) = t) ▸
      α (MooreInterval.castHomeomorph h.symm t)
  continuous_ambient := by
    have heq : (fun t : MooreInterval m ↦ HasAmbientSpace.val t
        ((MooreInterval.ext (by simp) :
          MooreInterval.castHomeomorph h (MooreInterval.castHomeomorph h.symm t) = t) ▸
          α (MooreInterval.castHomeomorph h.symm t))) =
        fun t : MooreInterval m ↦ α.ambientMap (MooreInterval.castHomeomorph h.symm t) := by
      funext t
      rw [HasAmbientSpace.val_eq_rec (Y := Y), MoorePathP.ambientMap_apply,
        HasAmbientSpace.val_pullback]
    rw [heq]
    exact α.ambientMap.continuous.comp (MooreInterval.castHomeomorph h.symm).continuous
  source_eq := by
    apply HasAmbientSpace.val_injective (MooreInterval.zero m)
    rw [HasAmbientSpace.val_eq_rec (Y := Y)]
    have h0 : MooreInterval.castHomeomorph h.symm (MooreInterval.zero m) = MooreInterval.zero n :=
      MooreInterval.castHomeomorph_zero h.symm
    have hval : HasAmbientSpace.val
        (MooreInterval.castHomeomorph h
          (MooreInterval.castHomeomorph h.symm (MooreInterval.zero m)))
        (α (MooreInterval.castHomeomorph h.symm (MooreInterval.zero m))) =
        α.ambientMap (MooreInterval.castHomeomorph h.symm (MooreInterval.zero m)) := by
      rw [MoorePathP.ambientMap_apply, HasAmbientSpace.val_pullback]
    rw [hval, h0, MoorePathP.ambientMap_apply, α.apply_zero, HasAmbientSpace.val_pullback, ha]
  target_eq := by
    apply HasAmbientSpace.val_injective (MooreInterval.last m)
    rw [HasAmbientSpace.val_eq_rec (Y := Y)]
    have h1 : MooreInterval.castHomeomorph h.symm (MooreInterval.last m) = MooreInterval.last n :=
      MooreInterval.castHomeomorph_last h.symm
    have hval : HasAmbientSpace.val
        (MooreInterval.castHomeomorph h
          (MooreInterval.castHomeomorph h.symm (MooreInterval.last m)))
        (α (MooreInterval.castHomeomorph h.symm (MooreInterval.last m))) =
        α.ambientMap (MooreInterval.castHomeomorph h.symm (MooreInterval.last m)) := by
      rw [MoorePathP.ambientMap_apply, HasAmbientSpace.val_pullback]
    rw [hval, h1, MoorePathP.ambientMap_apply, α.apply_last, HasAmbientSpace.val_pullback, hb]

@[simp, grind =] theorem val_castLength_apply {n m : ℕ} (h : n = m)
    (Y : MooreInterval m → Type u) [HasAmbientSpace (MooreInterval m) Y E]
    {a : Y (MooreInterval.zero m)} {b : Y (MooreInterval.last m)}
    {a' : Y (MooreInterval.castHomeomorph h (MooreInterval.zero n))}
    {b' : Y (MooreInterval.castHomeomorph h (MooreInterval.last n))}
    (α : MoorePathP n (fun t ↦ Y (MooreInterval.castHomeomorph h t)) a' b')
    (ha : HasAmbientSpace.val _ a' = HasAmbientSpace.val _ a)
    (hb : HasAmbientSpace.val _ b' = HasAmbientSpace.val _ b)
    (t : MooreInterval m) :
    HasAmbientSpace.val t (castLength h Y α ha hb t) =
      HasAmbientSpace.val (Y := fun s ↦ Y (MooreInterval.castHomeomorph h s))
        (MooreInterval.castHomeomorph h.symm t)
        (α (MooreInterval.castHomeomorph h.symm t)) :=
  (HasAmbientSpace.val_eq_rec (Y := Y) _ _).trans (HasAmbientSpace.val_pullback _ _ _).symm

theorem ambientMap_castLength_apply {n m : ℕ} (h : n = m)
    (Y : MooreInterval m → Type u) [HasAmbientSpace (MooreInterval m) Y E]
    {a : Y (MooreInterval.zero m)} {b : Y (MooreInterval.last m)}
    {a' : Y (MooreInterval.castHomeomorph h (MooreInterval.zero n))}
    {b' : Y (MooreInterval.castHomeomorph h (MooreInterval.last n))}
    (α : MoorePathP n (fun t ↦ Y (MooreInterval.castHomeomorph h t)) a' b')
    (ha : HasAmbientSpace.val _ a' = HasAmbientSpace.val _ a)
    (hb : HasAmbientSpace.val _ b' = HasAmbientSpace.val _ b)
    (t : MooreInterval m) :
    (castLength h Y α ha hb).ambientMap t =
      α.ambientMap (MooreInterval.castHomeomorph h.symm t) := by
  rw [MoorePathP.ambientMap_apply, MoorePathP.ambientMap_apply]
  exact val_castLength_apply h Y α ha hb t

end CastLength

/-! ### Generalized level-2 coherence `Perm2Gen` and explicit `Perm2` -/

section Perm2GenSection

variable {X : Type u} [TopologicalSpace X]

/-- Fiber family `λ i. Path_{nB + nC} X (μ A (BC i)) (μ (BC i) A)` for generalized level-2
permutahedral coherence. -/
abbrev perm2GenLine {nBC : ℕ} (nInner : ℕ) (μ : X → X → X) (A : X) {B C : X}
    (BC : MooreCubePath nBC X (μ B C) (μ C B)) (i : MooreInterval nBC) : Type u :=
  MooreCubePath nInner X (μ A (BC i)) (μ (BC i) A)

/-- Left endpoint `μ' B AB C AC` of `Perm2Gen` at `i = 0`. -/
def perm2GenLHS {nB nC nBC : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B : X)
    (AB : MooreCubePath nB X (μ A B) (μ B A)) (C : X)
    (AC : MooreCubePath nC X (μ A C) (μ C A)) (BC : MooreCubePath nBC X (μ B C) (μ C B)) :
    perm2GenLine (nB + nC) μ A BC (MooreInterval.zero nBC) :=
  mulDerivOver μ A B C AB AC rfl BC.apply_zero.symm

/-- Right endpoint `μ' C AC B AB` of `Perm2Gen` at `i = nBC`. -/
def perm2GenRHS {nB nC nBC : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B : X)
    (AB : MooreCubePath nB X (μ A B) (μ B A)) (C : X)
    (AC : MooreCubePath nC X (μ A C) (μ C A)) (BC : MooreCubePath nBC X (μ B C) (μ C B)) :
    perm2GenLine (nB + nC) μ A BC (MooreInterval.last nBC) :=
  mulDerivOver μ A C B AC AB (Nat.add_comm nC nB) BC.apply_last.symm

@[simp, grind =] theorem perm2GenLHS_apply {nB nC nBC : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A)) (C : X)
    (AC : MooreCubePath nC X (μ A C) (μ C A)) (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (t : MooreInterval (nB + nC)) :
    perm2GenLHS μ A B AB C AC BC t = mulDeriv μ A B C AB AC t :=
  mulDerivOver_rfl_apply μ A B C AB AC BC.apply_zero.symm t

@[simp, grind =] theorem perm2GenRHS_apply {nB nC nBC : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A)) (C : X)
    (AC : MooreCubePath nC X (μ A C) (μ C A)) (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (t : MooreInterval (nB + nC)) :
    perm2GenRHS μ A B AB C AC BC t =
      mulDeriv μ A C B AC AB (MooreInterval.castHomeomorph (Nat.add_comm nC nB).symm t) :=
  mulDerivOver_apply μ A C B AC AB (Nat.add_comm nC nB) BC.apply_last.symm t

end Perm2GenSection

/-- Generalized level-2 permutahedral coherence `PathP_{nBC} (λ i. Path_{nB + nC} ...)`. -/
abbrev Perm2Gen (X : Type u) [TopologicalSpace X] (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] {nB nC nBC : ℕ} (A B : X)
    (AB : MooreCubePath nB X (μ A B) (μ B A)) (C : X)
    (AC : MooreCubePath nC X (μ A C) (μ C A)) (BC : MooreCubePath nBC X (μ B C) (μ C B)) :
    Type u :=
  MoorePathP nBC (perm2GenLine (nB + nC) μ A BC)
    (perm2GenLHS μ A B AB C AC BC) (perm2GenRHS μ A B AB C AC BC)

section Perm2Section

variable {X : Type u} [TopologicalSpace X]

/-- Fiber family `λ i. Path₂ X (μ A (BC i)) (μ (BC i) A)` for `Perm2` (`main.tex`, line 609). -/
abbrev perm2Line (μ : X → X → X) (A : X) {B C : X} (BC : Perm1 X μ B C)
    (i : MooreInterval 1) : Type u :=
  perm2GenLine 2 μ A BC i

/-- Left endpoint of `Perm2`: `(λ j. μ (AB j) C) · (λ j. μ B (AC j))` (`main.tex`, line 610). -/
abbrev perm2LHS (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B : X)
    (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C) :
    perm2Line μ A BC (MooreInterval.zero 1) :=
  perm2GenLHS μ A B AB C AC BC

/-- Right endpoint of `Perm2`: `(λ j. μ (AC j) B) · (λ j. μ C (AB j))` (`main.tex`, line 611). -/
abbrev perm2RHS (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B : X)
    (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C) :
    perm2Line μ A BC (MooreInterval.last 1) :=
  perm2GenRHS μ A B AB C AC BC

theorem perm2LHS_apply (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B : X)
    (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (j : MooreInterval 2) :
    perm2LHS μ A B AB C AC BC j = mulDeriv μ A B C AB AC j :=
  perm2GenLHS_apply μ A B AB C AC BC j

theorem perm2RHS_apply (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (A B : X)
    (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (j : MooreInterval 2) :
    perm2RHS μ A B AB C AC BC j = mulDeriv μ A C B AC AB j := by
  rw [perm2GenRHS_apply]; congr 1; apply MooreInterval.ext; simp

end Perm2Section

/-- Level 2 of the permutahedral coherence hierarchy (`main.tex`, lines 608–611 & 694–700):
`(Perm X μ)₂ A B AB C AC BC`. -/
abbrev Perm2 (X : Type u) [TopologicalSpace X] (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] (A B : X) (AB : Perm1 X μ A B) (C : X)
    (AC : Perm1 X μ A C) (BC : Perm1 X μ B C) : Type u :=
  MoorePathP 1 (perm2Line μ A BC) (perm2LHS μ A B AB C AC BC) (perm2RHS μ A B AB C AC BC)

/-! ### Generalized level-3 coherence `Perm3Gen` and 4-permutahedron `Perm3` -/

section Perm3Section

variable {X : Type u} [TopologicalSpace X]

/-- Helper building one half of the boundary of `Perm3Gen` (length `nBC + nBD` in `j`, inner
length `nB + (nC + nD)` in `k`) via `MoorePathP.compOver`, used for both `perm3GenLHS` and
`perm3GenRHS` (and for `perm4Line` in `PermFive.lean`). -/
def perm3GenHalf {nB nC nD nBC nBD : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    {xCD : X} (hxCD : μ C D = xCD)
    (ACDx : MooreCubePath (nC + nD) X (μ A xCD) (μ xCD A))
    (hACDx : ∀ t, ACDx t = mulDeriv μ A C D AC AD t)
    (P : MooreCubePath (nBC + nBD) X (μ B xCD) (μ xCD B))
    (hP : ∀ j, P j = mulDeriv μ B C D BC BD j) :
    Perm2Gen X μ A B AB xCD ACDx P :=
  let α : MoorePathP nBC (fun j ↦ perm2GenLine (nB + (nC + nD)) μ A P (MooreInterval.inl nBC nBD j))
      (mulDerivOver μ A (BC (MooreInterval.zero nBC)) D (ABC (MooreInterval.zero nBC)) AD
        (Nat.add_assoc nB nC nD) (by rw [hP, mulDeriv_apply_inl]))
      (mulDerivOver μ A (BC (MooreInterval.last nBC)) D (ABC (MooreInterval.last nBC)) AD
        (Nat.add_assoc nB nC nD) (by rw [hP, mulDeriv_apply_inl])) :=
    { toFun := fun j ↦
        mulDerivOver μ A (BC j) D (ABC j) AD (Nat.add_assoc nB nC nD)
          (by rw [hP, mulDeriv_apply_inl])
      continuous_ambient := by
        change Continuous fun j : MooreInterval nBC ↦
          (mulDerivOver μ A (BC j) D (ABC j) AD (Nat.add_assoc nB nC nD) _).toContinuousMap
        exact continuous_mulDerivOver_toContinuousMap μ A (fun j ↦ BC j) (fun _ ↦ D)
          (fun j ↦ P (MooreInterval.inl nBC nBD j)) (fun j ↦ ABC j) (fun _ ↦ AD)
          (Nat.add_assoc nB nC nD) (fun j ↦ by rw [hP, mulDeriv_apply_inl])
          (map_continuous BC) continuous_const
          (continuous_eval_mooreCubePath ABC)
          ((map_continuous AD).comp continuous_snd)
      source_eq := rfl
      target_eq := rfl }
  let β : MoorePathP nBD (fun j ↦ perm2GenLine (nB + (nC + nD)) μ A P (MooreInterval.inr nBC nBD j))
      (mulDerivOver μ A C (BD (MooreInterval.zero nBD)) AC (ABD (MooreInterval.zero nBD))
        (Nat.add_left_comm nC nB nD) (by rw [hP, mulDeriv_apply_inr]))
      (mulDerivOver μ A C (BD (MooreInterval.last nBD)) AC (ABD (MooreInterval.last nBD))
        (Nat.add_left_comm nC nB nD) (by rw [hP, mulDeriv_apply_inr])) :=
    { toFun := fun j ↦
        mulDerivOver μ A C (BD j) AC (ABD j) (Nat.add_left_comm nC nB nD)
          (by rw [hP, mulDeriv_apply_inr])
      continuous_ambient := by
        change Continuous fun j : MooreInterval nBD ↦
          (mulDerivOver μ A C (BD j) AC (ABD j) (Nat.add_left_comm nC nB nD) _).toContinuousMap
        exact continuous_mulDerivOver_toContinuousMap μ A (fun _ ↦ C) (fun j ↦ BD j)
          (fun j ↦ P (MooreInterval.inr nBC nBD j)) (fun _ ↦ AC) (fun j ↦ ABD j)
          (Nat.add_left_comm nC nB nD) (fun j ↦ by rw [hP, mulDeriv_apply_inr])
          continuous_const (map_continuous BD)
          ((map_continuous AC).comp continuous_snd)
          (continuous_eval_mooreCubePath ABD)
      source_eq := rfl
      target_eq := rfl }
  MoorePathP.compOver (perm2GenLine (nB + (nC + nD)) μ A P) α β
    (by
      apply ContinuousMap.ext; intro k
      change mulDerivOver μ A (BC (MooreInterval.zero nBC)) D (ABC (MooreInterval.zero nBC)) AD
          (Nat.add_assoc nB nC nD) _ k =
        perm2GenLHS μ A B AB xCD ACDx P k
      rw [mulDerivOver_apply, perm2GenLHS_apply]
      have hL : mulDeriv μ A (BC (MooreInterval.zero nBC)) D (ABC (MooreInterval.zero nBC)) AD
          (MooreInterval.castHomeomorph (Nat.add_assoc nB nC nD).symm k) =
          mulDeriv μ A (μ B C) D (mulDeriv μ A B C AB AC) AD
            (MooreInterval.castHomeomorph (Nat.add_assoc nB nC nD).symm k) := by
        rw [mulDeriv_def, mulDeriv_def]
        split_ifs
        · congr 1
          have h0 : ABC (MooreInterval.zero nBC) = perm2GenLHS μ A B AB C AC BC := ABC.apply_zero
          change (ABC (MooreInterval.zero nBC)) _ = _
          rw [h0, perm2GenLHS_apply]
        · rw [BC.apply_zero]
      have hR : mulDeriv μ A B xCD AB ACDx k =
          mulDeriv μ A B (μ C D) AB (mulDeriv μ A C D AC AD) k := by
        rw [mulDeriv_def, mulDeriv_def]
        split_ifs
        · rw [hxCD]
        · rw [hACDx]
      rw [hL, hR]
      exact (mulDeriv_assoc_apply μ A B C D AB AC AD _ k
        (MooreInterval.coe_castHomeomorph _ k)).symm)
    (by
      apply ContinuousMap.ext; intro k
      change mulDerivOver μ A (BC (MooreInterval.last nBC)) D (ABC (MooreInterval.last nBC)) AD
          (Nat.add_assoc nB nC nD) _ k =
        mulDerivOver μ A C (BD (MooreInterval.zero nBD)) AC (ABD (MooreInterval.zero nBD))
          (Nat.add_left_comm nC nB nD) _ k
      rw [mulDerivOver_apply, mulDerivOver_apply]
      let k₁ : MooreInterval ((nC + nB) + nD) :=
        MooreInterval.castHomeomorph (by omega : nB + (nC + nD) = (nC + nB) + nD) k
      have hL : mulDeriv μ A (BC (MooreInterval.last nBC)) D (ABC (MooreInterval.last nBC)) AD
          (MooreInterval.castHomeomorph (Nat.add_assoc nB nC nD).symm k) =
          mulDeriv μ A (μ C B) D (mulDeriv μ A C B AC AB) AD k₁ := by
        have hk : (MooreInterval.castHomeomorph (Nat.add_assoc nB nC nD).symm k : ℝ) = (k₁ : ℝ) :=
          by simp [k₁]
        rcases le_total (k₁ : ℝ) ((nB + nC : ℕ) : ℝ) with h | h
        · have h' : (MooreInterval.castHomeomorph (Nat.add_assoc nB nC nD).symm k : ℝ) ≤
              ((nB + nC : ℕ) : ℝ) := by rw [hk]; exact h
          have h'' : (k₁ : ℝ) ≤ ((nC + nB : ℕ) : ℝ) := by
            have : ((nB + nC : ℕ) : ℝ) = ((nC + nB : ℕ) : ℝ) := by push_cast; ring
            linarith
          rw [mulDeriv_apply_of_le _ _ _ _ _ _ h', mulDeriv_apply_of_le _ _ _ _ _ _ h'']
          have h1 : ABC (MooreInterval.last nBC) = perm2GenRHS μ A B AB C AC BC := ABC.apply_last
          rw [h1, perm2GenRHS_apply]
          congr 2; apply MooreInterval.ext
          rw [MooreInterval.coe_castHomeomorph, MooreInterval.coe_leftProj,
            MooreInterval.coe_leftProj, min_eq_left h', min_eq_left h'', hk]
        · have h' : ((nB + nC : ℕ) : ℝ) ≤
              (MooreInterval.castHomeomorph (Nat.add_assoc nB nC nD).symm k : ℝ) := by
            rw [hk]; exact h
          have h'' : ((nC + nB : ℕ) : ℝ) ≤ (k₁ : ℝ) := by
            have : ((nB + nC : ℕ) : ℝ) = ((nC + nB : ℕ) : ℝ) := by push_cast; ring
            linarith
          rw [mulDeriv_apply_of_ge _ _ _ _ _ _ h', mulDeriv_apply_of_ge _ _ _ _ _ _ h'',
            BC.apply_last]
          congr 2; apply MooreInterval.ext
          rw [MooreInterval.coe_rightProj, MooreInterval.coe_rightProj, hk]
          have : ((nB + nC : ℕ) : ℝ) = ((nC + nB : ℕ) : ℝ) := by push_cast; ring
          rw [this]
      have hR : mulDeriv μ A C (BD (MooreInterval.zero nBD)) AC (ABD (MooreInterval.zero nBD))
          (MooreInterval.castHomeomorph (Nat.add_left_comm nC nB nD).symm k) =
          mulDeriv μ A C (μ B D) AC (mulDeriv μ A B D AB AD)
            (MooreInterval.castHomeomorph (Nat.add_left_comm nC nB nD).symm k) := by
        rw [mulDeriv_def, mulDeriv_def]
        split_ifs
        · rw [BD.apply_zero]
        · have h0 : ABD (MooreInterval.zero nBD) = perm2GenLHS μ A B AB D AD BD := ABD.apply_zero
          rw [h0]; simp only [perm2GenLHS_apply]
      rw [hL, hR]
      exact (mulDeriv_assoc_apply μ A C B D AC AB AD k₁ _ (by simp [k₁])).symm)
    (by
      apply ContinuousMap.ext; intro k
      change mulDerivOver μ A C (BD (MooreInterval.last nBD)) AC (ABD (MooreInterval.last nBD))
          (Nat.add_left_comm nC nB nD) _ k =
        perm2GenRHS μ A B AB xCD ACDx P k
      rw [mulDerivOver_apply, perm2GenRHS_apply]
      let k₂ : MooreInterval (nC + (nD + nB)) :=
        MooreInterval.castHomeomorph (by omega : nB + (nC + nD) = nC + (nD + nB)) k
      have hL : mulDeriv μ A C (BD (MooreInterval.last nBD)) AC (ABD (MooreInterval.last nBD))
          (MooreInterval.castHomeomorph (Nat.add_left_comm nC nB nD).symm k) =
          mulDeriv μ A C (μ D B) AC (mulDeriv μ A D B AD AB) k₂ := by
        have hk : (MooreInterval.castHomeomorph (Nat.add_left_comm nC nB nD).symm k : ℝ) =
            (k₂ : ℝ) := by simp [k₂]
        rcases le_total (k₂ : ℝ) (nC : ℝ) with h | h
        · have h' : (MooreInterval.castHomeomorph (Nat.add_left_comm nC nB nD).symm k : ℝ) ≤
              (nC : ℝ) := by rw [hk]; exact h
          rw [mulDeriv_apply_of_le _ _ _ _ _ _ h', mulDeriv_apply_of_le _ _ _ _ _ _ h,
            BD.apply_last]
          congr 2; apply MooreInterval.ext
          rw [MooreInterval.coe_leftProj, MooreInterval.coe_leftProj, min_eq_left h',
            min_eq_left h, hk]
        · have h' : (nC : ℝ) ≤
              (MooreInterval.castHomeomorph (Nat.add_left_comm nC nB nD).symm k : ℝ) := by
            rw [hk]; exact h
          rw [mulDeriv_apply_of_ge _ _ _ _ _ _ h', mulDeriv_apply_of_ge _ _ _ _ _ _ h]
          have h1 : ABD (MooreInterval.last nBD) = perm2GenRHS μ A B AB D AD BD := ABD.apply_last
          rw [h1, perm2GenRHS_apply]
          congr 2; apply MooreInterval.ext
          rw [MooreInterval.coe_castHomeomorph, MooreInterval.coe_rightProj,
            MooreInterval.coe_rightProj, hk]
      have hR : mulDeriv μ A xCD B ACDx AB
          (MooreInterval.castHomeomorph (Nat.add_comm (nC + nD) nB).symm k) =
          mulDeriv μ A (μ C D) B (mulDeriv μ A C D AC AD) AB
            (MooreInterval.castHomeomorph (Nat.add_comm (nC + nD) nB).symm k) := by
        rw [mulDeriv_def, mulDeriv_def]
        split_ifs
        · rw [hACDx]
        · rw [hxCD]
      rw [hL, hR]
      exact mulDeriv_assoc_apply μ A C D B AC AD AB _ k₂ (by simp [k₂]))

theorem perm3GenHalf_apply_of_le {nB nC nD nBC nBD : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    {xCD : X} (hxCD : μ C D = xCD)
    (ACDx : MooreCubePath (nC + nD) X (μ A xCD) (μ xCD A))
    (hACDx : ∀ t, ACDx t = mulDeriv μ A C D AC AD t)
    (P : MooreCubePath (nBC + nBD) X (μ B xCD) (μ xCD B))
    (hP : ∀ j, P j = mulDeriv μ B C D BC BD j)
    {j : MooreInterval (nBC + nBD)} (hj : (j : ℝ) ≤ (nBC : ℝ))
    (k : MooreInterval (nB + (nC + nD))) :
    perm3GenHalf μ A B AB C AC BC ABC D AD BD ABD hxCD ACDx hACDx P hP j k =
      mulDeriv μ A (BC (MooreInterval.leftProj nBC nBD j)) D
        (ABC (MooreInterval.leftProj nBC nBD j)) AD
        (MooreInterval.castHomeomorph (Nat.add_assoc nB nC nD).symm k) := by
  have h0 : perm3GenHalf μ A B AB C AC BC ABC D AD BD ABD hxCD ACDx hACDx P hP j k =
      (perm3GenHalf μ A B AB C AC BC ABC D AD BD ABD hxCD ACDx hACDx P hP).ambientMap j k := by
    rw [MoorePathP.ambientMap_apply]; rfl
  rw [h0]
  dsimp only [perm3GenHalf]
  rw [MoorePathP.ambientMap_compOver_of_le _ _ _ _ _ _ hj, MoorePathP.ambientMap_apply]
  change mulDerivOver μ A (BC (MooreInterval.leftProj nBC nBD j)) D
    (ABC (MooreInterval.leftProj nBC nBD j)) AD (Nat.add_assoc nB nC nD)
    (by rw [hP, mulDeriv_apply_inl]) k = _
  rw [mulDerivOver_apply]

theorem perm3GenHalf_apply_of_ge {nB nC nD nBC nBD : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    {xCD : X} (hxCD : μ C D = xCD)
    (ACDx : MooreCubePath (nC + nD) X (μ A xCD) (μ xCD A))
    (hACDx : ∀ t, ACDx t = mulDeriv μ A C D AC AD t)
    (P : MooreCubePath (nBC + nBD) X (μ B xCD) (μ xCD B))
    (hP : ∀ j, P j = mulDeriv μ B C D BC BD j)
    {j : MooreInterval (nBC + nBD)} (hj : (nBC : ℝ) ≤ (j : ℝ))
    (k : MooreInterval (nB + (nC + nD))) :
    perm3GenHalf μ A B AB C AC BC ABC D AD BD ABD hxCD ACDx hACDx P hP j k =
      mulDeriv μ A C (BD (MooreInterval.rightProj nBC nBD j)) AC
        (ABD (MooreInterval.rightProj nBC nBD j))
        (MooreInterval.castHomeomorph (Nat.add_left_comm nC nB nD).symm k) := by
  have h0 : perm3GenHalf μ A B AB C AC BC ABC D AD BD ABD hxCD ACDx hACDx P hP j k =
      (perm3GenHalf μ A B AB C AC BC ABC D AD BD ABD hxCD ACDx hACDx P hP).ambientMap j k := by
    rw [MoorePathP.ambientMap_apply]; rfl
  rw [h0]
  dsimp only [perm3GenHalf]
  rw [MoorePathP.ambientMap_compOver_of_ge _ _ _ _ _ _ hj, MoorePathP.ambientMap_apply]
  change mulDerivOver μ A C (BD (MooreInterval.rightProj nBC nBD j)) AC
    (ABD (MooreInterval.rightProj nBC nBD j)) (Nat.add_left_comm nC nB nD)
    (by rw [hP, mulDeriv_apply_inr]) k = _
  rw [mulDerivOver_apply]

/-- Fiber family `λ i. Perm2Gen X μ A B AB (CD i) (ACD i) (BCD i)` for generalized level-3
permutahedral coherence. -/
abbrev perm3GenLine {nB nC nD nBC nBD nCD : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (CD : MooreCubePath nCD X (μ C D) (μ D C))
    (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD)
    (i : MooreInterval nCD) : Type u :=
  Perm2Gen X μ A B AB (CD i) (ACD i) (BCD i)

/-- Left endpoint of `Perm3Gen` at `i = 0`. -/
def perm3GenLHS {nB nC nD nBC nBD nCD : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    (CD : MooreCubePath nCD X (μ C D) (μ D C))
    (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD) :
    perm3GenLine μ A B AB C AC BC D AD BD CD ACD BCD (MooreInterval.zero nCD) :=
  perm3GenHalf μ A B AB C AC BC ABC D AD BD ABD CD.apply_zero.symm
    (ACD (MooreInterval.zero nCD))
    (fun t ↦ by rw [ACD.apply_zero, perm2GenLHS_apply])
    (BCD (MooreInterval.zero nCD))
    (fun j ↦ by rw [BCD.apply_zero, perm2GenLHS_apply])

/-- Right endpoint of `Perm3Gen` at `i = nCD`. -/
def perm3GenRHS {nB nC nD nBC nBD nCD : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    (CD : MooreCubePath nCD X (μ C D) (μ D C))
    (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD) :
    perm3GenLine μ A B AB C AC BC D AD BD CD ACD BCD (MooreInterval.last nCD) :=
  let P' : MooreCubePath (nBD + nBC) X (μ B (CD (MooreInterval.last nCD)))
      (μ (CD (MooreInterval.last nCD)) B) :=
    MooreCubePath.cast (Nat.add_comm nBC nBD) rfl rfl (BCD (MooreInterval.last nCD))
  let ACD' : MooreCubePath (nD + nC) X (μ A (CD (MooreInterval.last nCD)))
      (μ (CD (MooreInterval.last nCD)) A) :=
    MooreCubePath.cast (Nat.add_comm nC nD) rfl rfl (ACD (MooreInterval.last nCD))
  let half :=
    perm3GenHalf μ A B AB D AD BD ABD C AC BC ABC CD.apply_last.symm ACD'
      (fun t ↦ by
        simp only [ACD', MooreCubePath.cast_apply, ACD.apply_last, perm2GenRHS_apply]
        congr 1; apply MooreInterval.ext; simp)
      P'
      (fun j ↦ by
        simp only [P', MooreCubePath.cast_apply, BCD.apply_last, perm2GenRHS_apply]
        congr 1; apply MooreInterval.ext; simp)
  let hlen : nB + (nD + nC) = nB + (nC + nD) := by omega
  let α : MoorePathP (nBD + nBC)
      (fun t ↦ perm2GenLine (nB + (nC + nD)) μ A (BCD (MooreInterval.last nCD))
        (MooreInterval.castHomeomorph (Nat.add_comm nBD nBC) t))
      (MooreCubePath.cast hlen
        (congrArg (μ A) (by simp [P'])) (congrArg (fun x ↦ μ x A) (by simp [P']))
        (half (MooreInterval.zero (nBD + nBC))))
      (MooreCubePath.cast hlen
        (congrArg (μ A) (by simp [P'])) (congrArg (fun x ↦ μ x A) (by simp [P']))
        (half (MooreInterval.last (nBD + nBC)))) :=
    { toFun := fun t ↦
        MooreCubePath.cast hlen
          (congrArg (μ A) (by simp only [P', MooreCubePath.cast_apply]))
          (congrArg (fun x ↦ μ x A) (by simp only [P', MooreCubePath.cast_apply]))
          (half t)
      continuous_ambient := by
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        have heq : (Function.uncurry fun (x : MooreInterval (nBD + nBC))
            (y : MooreInterval (nB + (nC + nD))) ↦
              (HasAmbientSpace.val
                (Y := fun t ↦ perm2GenLine (nB + (nC + nD)) μ A (BCD (MooreInterval.last nCD))
                  (MooreInterval.castHomeomorph (Nat.add_comm nBD nBC) t))
                x (MooreCubePath.cast hlen
                  (congrArg (μ A) (by simp only [P', MooreCubePath.cast_apply]))
                  (congrArg (fun z ↦ μ z A) (by simp only [P', MooreCubePath.cast_apply]))
                  (half x))) y) =
            fun p : MooreInterval (nBD + nBC) × MooreInterval (nB + (nC + nD)) ↦
              half p.1 (MooreInterval.castHomeomorph hlen.symm p.2) := by
          funext p
          change (MooreCubePath.cast hlen _ _ (half p.1)) p.2 = _
          exact MooreCubePath.cast_apply hlen _ _ (half p.1) p.2
        rw [heq]
        exact (continuous_eval_mooreCubePath half).comp
          (continuous_fst.prodMk ((MooreInterval.castHomeomorph hlen.symm).continuous.comp
            continuous_snd))
      source_eq := rfl
      target_eq := rfl }
  castLength (Nat.add_comm nBD nBC)
    (perm2GenLine (nB + (nC + nD)) μ A (BCD (MooreInterval.last nCD))) α
    (by
      apply ContinuousMap.ext; intro k
      change (MooreCubePath.cast hlen _ _ (half (MooreInterval.zero (nBD + nBC)))) k =
        perm2GenLHS μ A B AB (CD (MooreInterval.last nCD)) (ACD (MooreInterval.last nCD))
          (BCD (MooreInterval.last nCD)) k
      rw [MooreCubePath.cast_apply, half.apply_zero, perm2GenLHS_apply, perm2GenLHS_apply]
      have hk : (MooreInterval.castHomeomorph hlen.symm k : ℝ) = (k : ℝ) := by simp
      rcases le_total (k : ℝ) (nB : ℝ) with h | h
      · have h' : (MooreInterval.castHomeomorph hlen.symm k : ℝ) ≤ (nB : ℝ) := by
          rw [hk]; exact h
        rw [mulDeriv_apply_of_le _ _ _ _ _ _ h', mulDeriv_apply_of_le _ _ _ _ _ _ h]
        congr 2; apply MooreInterval.ext
        rw [MooreInterval.coe_leftProj, MooreInterval.coe_leftProj, min_eq_left h',
          min_eq_left h, hk]
      · have h' : (nB : ℝ) ≤ (MooreInterval.castHomeomorph hlen.symm k : ℝ) := by
          rw [hk]; exact h
        rw [mulDeriv_apply_of_ge _ _ _ _ _ _ h', mulDeriv_apply_of_ge _ _ _ _ _ _ h]
        simp only [ACD', MooreCubePath.cast_apply]
        congr 2; apply MooreInterval.ext
        rw [MooreInterval.coe_castHomeomorph, MooreInterval.coe_rightProj,
          MooreInterval.coe_rightProj, hk])
    (by
      apply ContinuousMap.ext; intro k
      change (MooreCubePath.cast hlen _ _ (half (MooreInterval.last (nBD + nBC)))) k =
        perm2GenRHS μ A B AB (CD (MooreInterval.last nCD)) (ACD (MooreInterval.last nCD))
          (BCD (MooreInterval.last nCD)) k
      rw [MooreCubePath.cast_apply, half.apply_last, perm2GenRHS_apply, perm2GenRHS_apply]
      let k₁ := MooreInterval.castHomeomorph (Nat.add_comm (nD + nC) nB).symm
        (MooreInterval.castHomeomorph hlen.symm k)
      let k₂ := MooreInterval.castHomeomorph (Nat.add_comm (nC + nD) nB).symm k
      have hk : (k₁ : ℝ) = (k₂ : ℝ) := by simp [k₁, k₂]
      rcases le_total (k₂ : ℝ) ((nC + nD : ℕ) : ℝ) with h | h
      · have h' : (k₁ : ℝ) ≤ ((nD + nC : ℕ) : ℝ) := by
          rw [hk]; have : ((nC + nD : ℕ) : ℝ) = ((nD + nC : ℕ) : ℝ) := by push_cast; ring
          linarith
        rw [mulDeriv_apply_of_le _ _ _ _ _ _ h', mulDeriv_apply_of_le _ _ _ _ _ _ h]
        simp only [ACD', MooreCubePath.cast_apply]
        congr 2; apply MooreInterval.ext
        rw [MooreInterval.coe_castHomeomorph, MooreInterval.coe_leftProj,
          MooreInterval.coe_leftProj, min_eq_left h', min_eq_left h, hk]
      · have h' : ((nD + nC : ℕ) : ℝ) ≤ (k₁ : ℝ) := by
          rw [hk]; have : ((nC + nD : ℕ) : ℝ) = ((nD + nC : ℕ) : ℝ) := by push_cast; ring
          linarith
        rw [mulDeriv_apply_of_ge _ _ _ _ _ _ h', mulDeriv_apply_of_ge _ _ _ _ _ _ h]
        congr 2; apply MooreInterval.ext
        rw [MooreInterval.coe_rightProj, MooreInterval.coe_rightProj, hk]
        have : ((nD + nC : ℕ) : ℝ) = ((nC + nD : ℕ) : ℝ) := by push_cast; ring
        rw [this])

end Perm3Section

/-- Generalized level-3 permutahedral coherence `Perm3Gen`. -/
abbrev Perm3Gen (X : Type u) [TopologicalSpace X] (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] {nB nC nD nBC nBD nCD : ℕ}
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    (CD : MooreCubePath nCD X (μ C D) (μ D C))
    (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD) : Type u :=
  MoorePathP nCD (perm3GenLine μ A B AB C AC BC D AD BD CD ACD BCD)
    (perm3GenLHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD)
    (perm3GenRHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD)

section Perm3ExplicitSection

variable {X : Type u} [TopologicalSpace X]

theorem perm3GenLHS_apply_of_le {nB nC nD nBC nBD nCD : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    (CD : MooreCubePath nCD X (μ C D) (μ D C))
    (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD)
    {j : MooreInterval (nBC + nBD)} (hj : (j : ℝ) ≤ (nBC : ℝ))
    (k : MooreInterval (nB + (nC + nD))) :
    perm3GenLHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      mulDeriv μ A (BC (MooreInterval.leftProj nBC nBD j)) D
        (ABC (MooreInterval.leftProj nBC nBD j)) AD
        (MooreInterval.castHomeomorph (Nat.add_assoc nB nC nD).symm k) :=
  perm3GenHalf_apply_of_le μ A B AB C AC BC ABC D AD BD ABD _ _ _ _ _ hj k

theorem perm3GenLHS_apply_of_ge {nB nC nD nBC nBD nCD : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    (CD : MooreCubePath nCD X (μ C D) (μ D C))
    (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD)
    {j : MooreInterval (nBC + nBD)} (hj : (nBC : ℝ) ≤ (j : ℝ))
    (k : MooreInterval (nB + (nC + nD))) :
    perm3GenLHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      mulDeriv μ A C (BD (MooreInterval.rightProj nBC nBD j)) AC
        (ABD (MooreInterval.rightProj nBC nBD j))
        (MooreInterval.castHomeomorph (Nat.add_left_comm nC nB nD).symm k) :=
  perm3GenHalf_apply_of_ge μ A B AB C AC BC ABC D AD BD ABD _ _ _ _ _ hj k

theorem perm3GenRHS_apply_of_le {nB nC nD nBC nBD nCD : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    (CD : MooreCubePath nCD X (μ C D) (μ D C))
    (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD)
    {j : MooreInterval (nBC + nBD)} (hj : (j : ℝ) ≤ (nBD : ℝ))
    (k : MooreInterval (nB + (nC + nD))) :
    perm3GenRHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      mulDeriv μ A (BD (MooreInterval.leftProj nBD nBC
          (MooreInterval.castHomeomorph (Nat.add_comm nBD nBC).symm j))) C
        (ABD (MooreInterval.leftProj nBD nBC
          (MooreInterval.castHomeomorph (Nat.add_comm nBD nBC).symm j))) AC
        (MooreInterval.castHomeomorph (by omega : nB + (nC + nD) = (nB + nD) + nC) k) := by
  have h0 : perm3GenRHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      (perm3GenRHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD).ambientMap j k := by
    rw [MoorePathP.ambientMap_apply]; rfl
  rw [h0]
  dsimp only [perm3GenRHS]
  rw [ambientMap_castLength_apply, MoorePathP.ambientMap_apply]
  change (MooreCubePath.cast _ _ _
    (perm3GenHalf μ A B AB D AD BD ABD C AC BC ABC _ _ _ _ _
      (MooreInterval.castHomeomorph (Nat.add_comm nBD nBC).symm j))) k = _
  rw [MooreCubePath.cast_apply]
  refine (perm3GenHalf_apply_of_le μ A B AB D AD BD ABD C AC BC ABC _ _ _ _ _
    (by simpa using hj) _).trans ?_
  congr 1; apply MooreInterval.ext; simp

theorem perm3GenRHS_apply_of_ge {nB nC nD nBC nBD nCD : ℕ} (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC)
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B))
    (ABD : Perm2Gen X μ A B AB D AD BD)
    (CD : MooreCubePath nCD X (μ C D) (μ D C))
    (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD)
    {j : MooreInterval (nBC + nBD)} (hj : (nBD : ℝ) ≤ (j : ℝ))
    (k : MooreInterval (nB + (nC + nD))) :
    perm3GenRHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      mulDeriv μ A D (BC (MooreInterval.rightProj nBD nBC
          (MooreInterval.castHomeomorph (Nat.add_comm nBD nBC).symm j))) AD
        (ABC (MooreInterval.rightProj nBD nBC
          (MooreInterval.castHomeomorph (Nat.add_comm nBD nBC).symm j)))
        (MooreInterval.castHomeomorph (by omega : nB + (nC + nD) = nD + (nB + nC)) k) := by
  have h0 : perm3GenRHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      (perm3GenRHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD).ambientMap j k := by
    rw [MoorePathP.ambientMap_apply]; rfl
  rw [h0]
  dsimp only [perm3GenRHS]
  rw [ambientMap_castLength_apply, MoorePathP.ambientMap_apply]
  change (MooreCubePath.cast _ _ _
    (perm3GenHalf μ A B AB D AD BD ABD C AC BC ABC _ _ _ _ _
      (MooreInterval.castHomeomorph (Nat.add_comm nBD nBC).symm j))) k = _
  rw [MooreCubePath.cast_apply]
  refine (perm3GenHalf_apply_of_ge μ A B AB D AD BD ABD C AC BC ABC _ _ _ _ _
    (by simpa using hj) _).trans ?_
  congr 1; apply MooreInterval.ext; simp

/-- Fiber family of the 4-permutahedron coherence `Perm3` (`main.tex`, lines 708–713). -/
abbrev perm3Line (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    (i : MooreInterval 1) : Type u :=
  perm3GenLine μ A B AB C AC BC D AD BD CD ACD BCD i

/-- Left endpoint of `Perm3` at `i = 0` (`main.tex`, lines 714–715). -/
abbrev perm3LHS (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD) :
    perm3Line μ A B AB C AC BC D AD BD CD ACD BCD (MooreInterval.zero 1) :=
  perm3GenLHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD

/-- Right endpoint of `Perm3` at `i = 1` (`main.tex`, lines 716–717). -/
abbrev perm3RHS (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD) :
    perm3Line μ A B AB C AC BC D AD BD CD ACD BCD (MooreInterval.last 1) :=
  perm3GenRHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD

end Perm3ExplicitSection

/-- Level 3 of the permutahedral coherence hierarchy (the 4-permutahedron, `main.tex`,
lines 704–717): `(Perm X μ)₃ A B AB C AC BC ABC D AD BD ABD CD ACD BCD`. -/
abbrev Perm3 (X : Type u) [TopologicalSpace X] (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD) : Type u :=
  MoorePathP 1 (perm3Line μ A B AB C AC BC D AD BD CD ACD BCD)
    (perm3LHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD)
    (perm3RHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD)

section Perm3Lemmas

variable {X : Type u} [TopologicalSpace X]

theorem perm3LHS_apply_of_le (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    {j : MooreInterval 2} (hj : (j : ℝ) ≤ (1 : ℝ)) (k : MooreInterval 3) :
    perm3LHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      mulDeriv μ A (BC (MooreInterval.leftProj 1 1 j)) D
        (ABC (MooreInterval.leftProj 1 1 j)) AD k := by
  refine (perm3GenLHS_apply_of_le μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD
    (by simpa using hj) k).trans ?_
  congr 1; apply MooreInterval.ext; simp

theorem perm3LHS_apply_of_ge (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    {j : MooreInterval 2} (hj : (1 : ℝ) ≤ (j : ℝ)) (k : MooreInterval 3) :
    perm3LHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      mulDeriv μ A C (BD (MooreInterval.rightProj 1 1 j)) AC
        (ABD (MooreInterval.rightProj 1 1 j)) k := by
  refine (perm3GenLHS_apply_of_ge μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD
    (by simpa using hj) k).trans ?_
  congr 1; apply MooreInterval.ext; simp

theorem perm3RHS_apply_of_le (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    {j : MooreInterval 2} (hj : (j : ℝ) ≤ (1 : ℝ)) (k : MooreInterval 3) :
    perm3RHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      mulDeriv μ A (BD (MooreInterval.leftProj 1 1 j)) C
        (ABD (MooreInterval.leftProj 1 1 j)) AC k := by
  refine (perm3GenRHS_apply_of_le μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD
    (by simpa using hj) k).trans ?_
  have hL : MooreInterval.leftProj 1 1 (MooreInterval.castHomeomorph (Nat.add_comm 1 1).symm j) =
      MooreInterval.leftProj 1 1 j := by apply MooreInterval.ext; simp
  rw [hL]
  congr 1; apply MooreInterval.ext; simp

theorem perm3RHS_apply_of_ge (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    {j : MooreInterval 2} (hj : (1 : ℝ) ≤ (j : ℝ)) (k : MooreInterval 3) :
    perm3RHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k =
      mulDeriv μ A D (BC (MooreInterval.rightProj 1 1 j)) AD
        (ABC (MooreInterval.rightProj 1 1 j)) k := by
  refine (perm3GenRHS_apply_of_ge μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD
    (by simpa using hj) k).trans ?_
  have hR : MooreInterval.rightProj 1 1 (MooreInterval.castHomeomorph (Nat.add_comm 1 1).symm j) =
      MooreInterval.rightProj 1 1 j := by apply MooreInterval.ext; simp
  rw [hR]
  congr 1; apply MooreInterval.ext; simp

@[simp, grind =] theorem perm3LHS_apply_inl (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    (j : MooreInterval 1) (k : MooreInterval 3) :
    perm3LHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD (MooreInterval.inl 1 1 j) k =
      mulDeriv μ A (BC j) D (ABC j) AD k := by
  rw [perm3LHS_apply_of_le μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD
    (by simpa using j.le_natCast) k, MooreInterval.leftProj_inl]

@[simp, grind =] theorem perm3LHS_apply_inr (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    (j : MooreInterval 1) (k : MooreInterval 3) :
    perm3LHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD (MooreInterval.inr 1 1 j) k =
      mulDeriv μ A C (BD j) AC (ABD j) k := by
  rw [perm3LHS_apply_of_ge μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD
    (by simp [j.nonneg]) k, MooreInterval.rightProj_inr]

@[simp, grind =] theorem perm3RHS_apply_inl (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    (j : MooreInterval 1) (k : MooreInterval 3) :
    perm3RHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD (MooreInterval.inl 1 1 j) k =
      mulDeriv μ A (BD j) C (ABD j) AC k := by
  rw [perm3RHS_apply_of_le μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD
    (by simpa using j.le_natCast) k, MooreInterval.leftProj_inl]

@[simp, grind =] theorem perm3RHS_apply_inr (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : Perm1 X μ A B) (C : X) (AC : Perm1 X μ A C) (BC : Perm1 X μ B C)
    (ABC : Perm2 X μ A B AB C AC BC) (D : X) (AD : Perm1 X μ A D) (BD : Perm1 X μ B D)
    (ABD : Perm2 X μ A B AB D AD BD) (CD : Perm1 X μ C D)
    (ACD : Perm2 X μ A C AC D AD CD) (BCD : Perm2 X μ B C BC D BD CD)
    (j : MooreInterval 1) (k : MooreInterval 3) :
    perm3RHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD (MooreInterval.inr 1 1 j) k =
      mulDeriv μ A D (BC j) AD (ABC j) k := by
  rw [perm3RHS_apply_of_ge μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD
    (by simp [j.nonneg]) k, MooreInterval.rightProj_inr]

end Perm3Lemmas

end

end Papers.arxiv_2407_10891
