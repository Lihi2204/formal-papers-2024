module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.MagnusLog

/-!
# Squarefree Bialgebra and Reutenauer's Dynkin–Specht–Wever Operator

This module constructs the squarefree associative `ℚ`-algebra `SFAlg q` (with `X_i^2 = 0`),
the bivariate squarefree algebra `SFAlg2 q`, the coproduct homomorphism
`sfCoprod : SFAlg q →ₐ[ℚ] SFAlg2 q`, and Reutenauer's degree-antipode contraction `sfMuDS`
proving `sf_dsw_primitive_full`: any primitive element `u ∈ SFAlg q` (`Δ u = u ⊗ 1 + 1 ⊗ u`)
satisfies the full-length Dynkin–Specht–Wever identity converting ordered products into
right-iterated commutators.

## Main definitions

* `Papers.arxiv_2404_02966.SFWord`, `SFWord2`: squarefree words and disjoint pairs over `Fin q`.
* `SFAlg`, `SFAlg2`: squarefree `ℚ`-algebras with coproduct `sfCoprod` and inclusions
  `sfInl`, `sfInr`.
* `permWord`: full-length squarefree word associated to a permutation `σ : Equiv.Perm (Fin q)`.

## Main results

* `sfCoeff_mul`: prefix-suffix convolution formula for multiplication in `SFAlg q`.
* `sf_dsw_primitive_full`: Dynkin–Specht–Wever identity on the full-length slice of any primitive
  element of `SFAlg q`.
-/

public section

noncomputable section

open Complex Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section SFAlgInternal

/-- Squarefree words over `Fin q` (`Nodup` lists). -/
abbrev SFWord (q : ℕ) := { w : List (Fin q) // w.Nodup }

/-- Pairs of disjoint squarefree words over `Fin q`. -/
@[ext]
structure SFWord2 (q : ℕ) where
  /-- First word of a disjoint squarefree pair. -/
  fst : List (Fin q)
  /-- Second word of a disjoint squarefree pair. -/
  snd : List (Fin q)
  nodup : (fst ++ snd).Nodup

instance instDecidableEqSFWord2 {q : ℕ} : DecidableEq (SFWord2 q) :=
  fun a b => decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd)
    ⟨fun ⟨h1, h2⟩ => SFWord2.ext h1 h2, fun h => ⟨congrArg SFWord2.fst h, congrArg SFWord2.snd h⟩⟩

/-- Squarefree associative `ℚ`-algebra `SFAlgRaw q = SFWord q →₀ ℚ` where `w₁ * w₂ = w₁ ++ w₂`
if `(w₁ ++ w₂).Nodup` and `0` otherwise. -/
abbrev SFAlgRaw (q : ℕ) := SFWord q →₀ ℚ

/-- Bivariate squarefree `ℚ`-algebra `SFAlg2Raw q = SFWord2 q →₀ ℚ`. -/
abbrev SFAlg2Raw (q : ℕ) := SFWord2 q →₀ ℚ

/-- Basis element of `SFAlgRaw q` indexed by a squarefree word. -/
def sfBasis {q : ℕ} (w : SFWord q) : SFAlgRaw q := Finsupp.single w 1
/-- Basis element of `SFAlg2Raw q` indexed by a disjoint squarefree word pair. -/
def sf2Basis {q : ℕ} (p : SFWord2 q) : SFAlg2Raw q := Finsupp.single p 1

/-- Multiplication on `SFAlgRaw q` by squarefree word concatenation. -/
def sfMul {q : ℕ} (f g : SFAlgRaw q) : SFAlgRaw q :=
  f.sum fun w₁ c₁ => g.sum fun w₂ c₂ =>
    if h : (w₁.1 ++ w₂.1).Nodup then Finsupp.single ⟨w₁.1 ++ w₂.1, h⟩ (c₁ * c₂) else 0

/-- Multiplicative identity of `SFAlgRaw q` (the empty word). -/
def sfOne {q : ℕ} : SFAlgRaw q := sfBasis ⟨[], List.nodup_nil⟩

lemma sfMul_single {q : ℕ} (w₁ w₂ : SFWord q) (c₁ c₂ : ℚ) :
    sfMul (Finsupp.single w₁ c₁) (Finsupp.single w₂ c₂) =
      if h : (w₁.1 ++ w₂.1).Nodup then Finsupp.single ⟨w₁.1 ++ w₂.1, h⟩ (c₁ * c₂) else 0 := by
  dsimp [sfMul]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma sfMul_add_left {q : ℕ} (f₁ f₂ g : SFAlgRaw q) :
    sfMul (f₁ + f₂) g = sfMul f₁ g + sfMul f₂ g := by
  dsimp [sfMul]
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun w c₁ c₂ => ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w₂ _ => ?_
  split_ifs <;> simp [add_mul, Finsupp.single_add]

lemma sfMul_add_right {q : ℕ} (f g₁ g₂ : SFAlgRaw q) :
    sfMul f (g₁ + g₂) = sfMul f g₁ + sfMul f g₂ := by
  dsimp [sfMul]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w₁ _ => ?_
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun w₂ c₁ c₂ => ?_)
  split_ifs <;> simp [mul_add, Finsupp.single_add]

lemma sfMul_zero_left {q : ℕ} (g : SFAlgRaw q) : sfMul 0 g = 0 := by
  simp [sfMul]

lemma sfMul_zero_right {q : ℕ} (f : SFAlgRaw q) : sfMul f 0 = 0 := by
  dsimp [sfMul]; simp

lemma sfMul_smul_left {q : ℕ} (r : ℚ) (f g : SFAlgRaw q) :
    sfMul (r • f) g = r • sfMul f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [sfMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => rw [smul_add, sfMul_add_left, sfMul_add_left, smul_add, ih₁, ih₂]
  | single w₁ c₁ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [sfMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => rw [sfMul_add_right, sfMul_add_right, smul_add, ih₁, ih₂]
    | single w₂ c₂ =>
      rw [Finsupp.smul_single, smul_eq_mul, sfMul_single, sfMul_single]
      split_ifs <;> simp [Finsupp.smul_single, mul_assoc]

lemma sfMul_assoc {q : ℕ} (f g h : SFAlgRaw q) :
    sfMul (sfMul f g) h = sfMul f (sfMul g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [sfMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => simp [sfMul_add_left, ih₁, ih₂]
  | single w₁ c₁ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [sfMul_zero_left, sfMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => simp [sfMul_add_left, sfMul_add_right, ih₁, ih₂]
    | single w₂ c₂ =>
      induction h using Finsupp.induction_linear with
      | zero => simp [sfMul_zero_right]
      | add h₁ h₂ ih₁ ih₂ => simp [sfMul_add_right, ih₁, ih₂]
      | single w₃ c₃ =>
        rw [sfMul_single, sfMul_single]
        by_cases h12 : (w₁.1 ++ w₂.1).Nodup <;> by_cases h23 : (w₂.1 ++ w₃.1).Nodup
        · simp only [h12, h23, ↓reduceDIte, sfMul_single]
          have heq : ((w₁.1 ++ w₂.1) ++ w₃.1).Nodup ↔ (w₁.1 ++ (w₂.1 ++ w₃.1)).Nodup := by
            rw [List.append_assoc]
          by_cases h123 : ((w₁.1 ++ w₂.1) ++ w₃.1).Nodup
          · have h123' : (w₁.1 ++ (w₂.1 ++ w₃.1)).Nodup := heq.mp h123
            simp only [h123, h123', ↓reduceDIte, mul_assoc]
            congr 1; exact Subtype.ext (List.append_assoc _ _ _)
          · have h123' : ¬ (w₁.1 ++ (w₂.1 ++ w₃.1)).Nodup := mt heq.mpr h123
            simp only [h123, h123', ↓reduceDIte]
        · simp only [h12, h23, ↓reduceDIte, sfMul_single, sfMul_zero_right]
          have hnot : ¬ ((w₁.1 ++ w₂.1) ++ w₃.1).Nodup := fun h => by
            rw [List.append_assoc] at h
            exact h23 (List.nodup_append.mp h).2.1
          simp only [hnot, ↓reduceDIte]
        · simp only [h12, h23, ↓reduceDIte, sfMul_single, sfMul_zero_left]
          have hnot : ¬ (w₁.1 ++ (w₂.1 ++ w₃.1)).Nodup := fun h => by
            rw [← List.append_assoc] at h
            exact h12 (List.nodup_append.mp h).1
          simp only [hnot, ↓reduceDIte]
        · simp only [h12, h23, ↓reduceDIte, sfMul_zero_left, sfMul_zero_right]

lemma sfMul_one_left {q : ℕ} (f : SFAlgRaw q) : sfMul sfOne f = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact sfMul_zero_right _
  | add f₁ f₂ ih₁ ih₂ => rw [sfMul_add_right, ih₁, ih₂]
  | single w c =>
    change sfMul (Finsupp.single ⟨[], List.nodup_nil⟩ 1) (Finsupp.single w c) = _
    rw [sfMul_single]; simp [w.2]

lemma sfMul_one_right {q : ℕ} (f : SFAlgRaw q) : sfMul f sfOne = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact sfMul_zero_left _
  | add f₁ f₂ ih₁ ih₂ => rw [sfMul_add_left, ih₁, ih₂]
  | single w c =>
    change sfMul (Finsupp.single w c) (Finsupp.single ⟨[], List.nodup_nil⟩ 1) = _
    rw [sfMul_single]; simp [w.2]

lemma sfMul_smul_right {q : ℕ} (r : ℚ) (f g : SFAlgRaw q) :
    sfMul f (r • g) = r • sfMul f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [sfMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => rw [sfMul_add_left, sfMul_add_left, smul_add, ih₁, ih₂]
  | single w₁ c₁ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [sfMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => rw [smul_add, sfMul_add_right, sfMul_add_right, smul_add, ih₁, ih₂]
    | single w₂ c₂ =>
      rw [Finsupp.smul_single, smul_eq_mul, sfMul_single, sfMul_single]
      split_ifs <;> simp [Finsupp.smul_single, mul_left_comm]

private local instance instRingSFAlgRaw {q : ℕ} : Ring (SFAlgRaw q) where
  mul := sfMul; one := sfOne; mul_assoc := sfMul_assoc
  zero_mul := sfMul_zero_left; mul_zero := sfMul_zero_right
  left_distrib := sfMul_add_right; right_distrib := sfMul_add_left
  one_mul := sfMul_one_left; mul_one := sfMul_one_right

private local instance instAlgebraRatSFAlgRaw {q : ℕ} : Algebra ℚ (SFAlgRaw q) :=
  Algebra.ofModule sfMul_smul_left sfMul_smul_right

/-- Multiplication on `SFAlg2Raw q` by componentwise squarefree concatenation. -/
def sf2Mul {q : ℕ} (f g : SFAlg2Raw q) : SFAlg2Raw q :=
  f.sum fun p₁ c₁ => g.sum fun p₂ c₂ =>
    if h : ((p₁.fst ++ p₂.fst) ++ (p₁.snd ++ p₂.snd)).Nodup then
      Finsupp.single ⟨p₁.fst ++ p₂.fst, p₁.snd ++ p₂.snd, h⟩ (c₁ * c₂)
    else 0

/-- Multiplicative identity of `SFAlg2Raw q` (pair of empty words). -/
def sf2One {q : ℕ} : SFAlg2Raw q := sf2Basis ⟨[], [], List.nodup_nil⟩

lemma sf2Mul_single {q : ℕ} (p₁ p₂ : SFWord2 q) (c₁ c₂ : ℚ) :
    sf2Mul (Finsupp.single p₁ c₁) (Finsupp.single p₂ c₂) =
      if h : ((p₁.fst ++ p₂.fst) ++ (p₁.snd ++ p₂.snd)).Nodup then
        Finsupp.single ⟨p₁.fst ++ p₂.fst, p₁.snd ++ p₂.snd, h⟩ (c₁ * c₂)
      else 0 := by
  dsimp [sf2Mul]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma sf2Mul_add_left {q : ℕ} (f₁ f₂ g : SFAlg2Raw q) :
    sf2Mul (f₁ + f₂) g = sf2Mul f₁ g + sf2Mul f₂ g := by
  dsimp [sf2Mul]
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun p c₁ c₂ => ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p₂ _ => ?_
  split_ifs <;> simp [add_mul, Finsupp.single_add]

lemma sf2Mul_add_right {q : ℕ} (f g₁ g₂ : SFAlg2Raw q) :
    sf2Mul f (g₁ + g₂) = sf2Mul f g₁ + sf2Mul f g₂ := by
  dsimp [sf2Mul]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p₁ _ => ?_
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun p₂ c₁ c₂ => ?_)
  split_ifs <;> simp [mul_add, Finsupp.single_add]

lemma sf2Mul_zero_left {q : ℕ} (g : SFAlg2Raw q) : sf2Mul 0 g = 0 := by
  simp [sf2Mul]

lemma sf2Mul_zero_right {q : ℕ} (f : SFAlg2Raw q) : sf2Mul f 0 = 0 := by
  dsimp [sf2Mul]; simp

lemma sf2Mul_smul_left {q : ℕ} (r : ℚ) (f g : SFAlg2Raw q) :
    sf2Mul (r • f) g = r • sf2Mul f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [sf2Mul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => rw [smul_add, sf2Mul_add_left, sf2Mul_add_left, smul_add, ih₁, ih₂]
  | single p₁ c₁ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [sf2Mul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => rw [sf2Mul_add_right, sf2Mul_add_right, smul_add, ih₁, ih₂]
    | single p₂ c₂ =>
      rw [Finsupp.smul_single, smul_eq_mul, sf2Mul_single, sf2Mul_single]
      split_ifs <;> simp [Finsupp.smul_single, mul_assoc]

private lemma sf2_nodup_triple {α : Type*} {a₁ a₂ b₁ b₂ c₁ c₂ : List α} :
    (((a₁ ++ b₁) ++ c₁) ++ ((a₂ ++ b₂) ++ c₂)).Nodup ↔
      ((a₁ ++ (b₁ ++ c₁)) ++ (a₂ ++ (b₂ ++ c₂))).Nodup := by
  simp only [List.append_assoc]

lemma sf2_nodup_left {α : Type*} {a₁ a₂ b₁ b₂ c₁ c₂ : List α}
    (h : ((a₁ ++ (b₁ ++ c₁)) ++ (a₂ ++ (b₂ ++ c₂))).Nodup) :
    ((a₁ ++ b₁) ++ (a₂ ++ b₂)).Nodup := by
  have hperm : List.Perm ((a₁ ++ (b₁ ++ c₁)) ++ (a₂ ++ (b₂ ++ c₂)))
      (((a₁ ++ b₁) ++ (a₂ ++ b₂)) ++ (c₁ ++ c₂)) := by
    simp only [List.append_assoc]
    have h1 : List.Perm (c₁ ++ (a₂ ++ (b₂ ++ c₂))) (a₂ ++ (b₂ ++ (c₁ ++ c₂))) := by
      calc List.Perm (c₁ ++ (a₂ ++ (b₂ ++ c₂))) ((a₂ ++ b₂) ++ (c₁ ++ c₂)) := by
            rw [← List.append_assoc a₂ b₂ c₂]
            exact (List.perm_append_comm.trans (by simp [List.append_assoc])).trans
              (List.Perm.append_left _ List.perm_append_comm)
        _ = a₂ ++ (b₂ ++ (c₁ ++ c₂)) := by simp [List.append_assoc]
    exact (List.Perm.append_left a₁ (List.Perm.append_left b₁ h1)).trans (by simp)
  exact (List.nodup_append.mp (hperm.nodup_iff.mp h)).1

lemma sf2_nodup_right {α : Type*} {a₁ a₂ b₁ b₂ c₁ c₂ : List α}
    (h : (((a₁ ++ b₁) ++ c₁) ++ ((a₂ ++ b₂) ++ c₂)).Nodup) :
    ((b₁ ++ c₁) ++ (b₂ ++ c₂)).Nodup := by
  have hperm : List.Perm (((a₁ ++ b₁) ++ c₁) ++ ((a₂ ++ b₂) ++ c₂))
      ((a₁ ++ a₂) ++ ((b₁ ++ c₁) ++ (b₂ ++ c₂))) := by
    simp only [List.append_assoc]
    have h1 : List.Perm ((b₁ ++ c₁) ++ (a₂ ++ (b₂ ++ c₂)))
        (a₂ ++ ((b₁ ++ c₁) ++ (b₂ ++ c₂))) := by
      rw [← List.append_assoc (b₁ ++ c₁) a₂]
      exact List.Perm.append_right _ List.perm_append_comm |>.trans (by simp [List.append_assoc])
    exact (List.Perm.append_left a₁ (by simpa [List.append_assoc] using h1)).trans (by simp)
  exact (List.nodup_append.mp (hperm.nodup_iff.mp h)).2.1

lemma sf2Mul_assoc {q : ℕ} (f g h : SFAlg2Raw q) :
    sf2Mul (sf2Mul f g) h = sf2Mul f (sf2Mul g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [sf2Mul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => simp [sf2Mul_add_left, ih₁, ih₂]
  | single p₁ c₁ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [sf2Mul_zero_left, sf2Mul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => simp [sf2Mul_add_left, sf2Mul_add_right, ih₁, ih₂]
    | single p₂ c₂ =>
      induction h using Finsupp.induction_linear with
      | zero => simp [sf2Mul_zero_right]
      | add h₁ h₂ ih₁ ih₂ => simp [sf2Mul_add_right, ih₁, ih₂]
      | single p₃ c₃ =>
        rw [sf2Mul_single, sf2Mul_single]
        by_cases h12 : ((p₁.fst ++ p₂.fst) ++ (p₁.snd ++ p₂.snd)).Nodup <;>
          by_cases h23 : ((p₂.fst ++ p₃.fst) ++ (p₂.snd ++ p₃.snd)).Nodup
        · simp only [h12, h23, ↓reduceDIte, sf2Mul_single]
          by_cases h123 : (((p₁.fst ++ p₂.fst) ++ p₃.fst) ++
              ((p₁.snd ++ p₂.snd) ++ p₃.snd)).Nodup
          · have h123' := sf2_nodup_triple.mp h123
            simp only [h123, h123', ↓reduceDIte, mul_assoc]
            congr 1; exact SFWord2.ext (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          · have h123' : ¬ ((p₁.fst ++ (p₂.fst ++ p₃.fst)) ++
                (p₁.snd ++ (p₂.snd ++ p₃.snd))).Nodup := mt sf2_nodup_triple.mpr h123
            simp only [h123, h123', ↓reduceDIte]
        · simp only [h12, h23, ↓reduceDIte, sf2Mul_single, sf2Mul_zero_right]
          have hnot : ¬ (((p₁.fst ++ p₂.fst) ++ p₃.fst) ++
              ((p₁.snd ++ p₂.snd) ++ p₃.snd)).Nodup := fun h => h23 (sf2_nodup_right h)
          simp only [hnot, ↓reduceDIte]
        · simp only [h12, h23, ↓reduceDIte, sf2Mul_single, sf2Mul_zero_left]
          have hnot : ¬ ((p₁.fst ++ (p₂.fst ++ p₃.fst)) ++
              (p₁.snd ++ (p₂.snd ++ p₃.snd))).Nodup := fun h => h12 (sf2_nodup_left h)
          simp only [hnot, ↓reduceDIte]
        · simp only [h12, h23, ↓reduceDIte, sf2Mul_zero_left, sf2Mul_zero_right]

lemma sf2Mul_one_left {q : ℕ} (f : SFAlg2Raw q) : sf2Mul sf2One f = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact sf2Mul_zero_right _
  | add f₁ f₂ ih₁ ih₂ => rw [sf2Mul_add_right, ih₁, ih₂]
  | single p c =>
    change sf2Mul (Finsupp.single ⟨[], [], List.nodup_nil⟩ 1) (Finsupp.single p c) = _
    rw [sf2Mul_single]; simp [p.nodup]

lemma sf2Mul_one_right {q : ℕ} (f : SFAlg2Raw q) : sf2Mul f sf2One = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact sf2Mul_zero_left _
  | add f₁ f₂ ih₁ ih₂ => rw [sf2Mul_add_left, ih₁, ih₂]
  | single p c =>
    change sf2Mul (Finsupp.single p c) (Finsupp.single ⟨[], [], List.nodup_nil⟩ 1) = _
    rw [sf2Mul_single]; simp [p.nodup]

lemma sf2Mul_smul_right {q : ℕ} (r : ℚ) (f g : SFAlg2Raw q) :
    sf2Mul f (r • g) = r • sf2Mul f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [sf2Mul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => rw [sf2Mul_add_left, sf2Mul_add_left, smul_add, ih₁, ih₂]
  | single p₁ c₁ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [sf2Mul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => rw [smul_add, sf2Mul_add_right, sf2Mul_add_right, smul_add, ih₁, ih₂]
    | single p₂ c₂ =>
      rw [Finsupp.smul_single, smul_eq_mul, sf2Mul_single, sf2Mul_single]
      split_ifs <;> simp [Finsupp.smul_single, mul_left_comm]

private local instance instRingSFAlg2Raw {q : ℕ} : Ring (SFAlg2Raw q) where
  mul := sf2Mul; one := sf2One; mul_assoc := sf2Mul_assoc
  zero_mul := sf2Mul_zero_left; mul_zero := sf2Mul_zero_right
  left_distrib := sf2Mul_add_right; right_distrib := sf2Mul_add_left
  one_mul := sf2Mul_one_left; mul_one := sf2Mul_one_right

private local instance instAlgebraRatSFAlg2Raw {q : ℕ} : Algebra ℚ (SFAlg2Raw q) :=
  Algebra.ofModule sf2Mul_smul_left sf2Mul_smul_right

private lemma sfMul_eq {q : ℕ} (f g : SFAlgRaw q) : f * g = sfMul f g := rfl
private lemma sf2Mul_eq {q : ℕ} (f g : SFAlg2Raw q) : f * g = sf2Mul f g := rfl

/-- Generator `X_i` in `SFAlgRaw q`. -/
private def sfGenRaw {q : ℕ} (i : Fin q) : SFAlgRaw q := sfBasis ⟨[i], List.nodup_singleton i⟩

/-- Left and right inclusions `SFAlgRaw q →ₐ[ℚ] SFAlg2Raw q` (`x ↦ x ⊗ 1` and `x ↦ 1 ⊗ x`). -/
private def sfInlRaw {q : ℕ} : SFAlgRaw q →ₐ[ℚ] SFAlg2Raw q :=
  AlgHom.ofLinearMap
    { toFun := fun f => f.sum fun w c =>
        Finsupp.single ⟨w.1, [], by simpa using w.2⟩ c
      map_add' := fun f g => Finsupp.sum_add_index' (fun _ => by simp)
        (fun w c₁ c₂ => by simp [Finsupp.single_add])
      map_smul' := fun r f => by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ =>
          rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [Finsupp.single_add]),
            Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [Finsupp.single_add]), smul_add, ih₁, ih₂]
        | single w c => simp [Finsupp.smul_single] }
    (by
      change (Finsupp.single (⟨[], List.nodup_nil⟩ : SFWord q) (1 : ℚ)).sum _ = sf2One
      rw [Finsupp.sum_single_index (by simp)]; rfl)
    (fun f g => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
      | single w₁ c₁ =>
        induction g using Finsupp.induction_linear with
        | zero => simp
        | add g₁ g₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
        | single w₂ c₂ =>
          change (sfMul (Finsupp.single w₁ c₁) (Finsupp.single w₂ c₂)).sum _ =
            sf2Mul ((Finsupp.single w₁ c₁).sum _) ((Finsupp.single w₂ c₂).sum _)
          rw [sfMul_single, Finsupp.sum_single_index (by simp),
            Finsupp.sum_single_index (by simp), sf2Mul_single]
          by_cases h1 : (w₁.1 ++ w₂.1).Nodup
          · simp only [h1, List.append_nil, ↓reduceDIte]
            rw [Finsupp.sum_single_index (by simp)]
          · simp only [h1, List.append_nil, ↓reduceDIte, Finsupp.sum_zero_index])

private def sfInrRaw {q : ℕ} : SFAlgRaw q →ₐ[ℚ] SFAlg2Raw q :=
  AlgHom.ofLinearMap
    { toFun := fun f => f.sum fun w c =>
        Finsupp.single ⟨[], w.1, by simpa using w.2⟩ c
      map_add' := fun f g => Finsupp.sum_add_index' (fun _ => by simp)
        (fun w c₁ c₂ => by simp [Finsupp.single_add])
      map_smul' := fun r f => by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ =>
          rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [Finsupp.single_add]),
            Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [Finsupp.single_add]), smul_add, ih₁, ih₂]
        | single w c => simp [Finsupp.smul_single] }
    (by
      change (Finsupp.single (⟨[], List.nodup_nil⟩ : SFWord q) (1 : ℚ)).sum _ = sf2One
      rw [Finsupp.sum_single_index (by simp)]; rfl)
    (fun f g => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
      | single w₁ c₁ =>
        induction g using Finsupp.induction_linear with
        | zero => simp
        | add g₁ g₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
        | single w₂ c₂ =>
          change (sfMul (Finsupp.single w₁ c₁) (Finsupp.single w₂ c₂)).sum _ =
            sf2Mul ((Finsupp.single w₁ c₁).sum _) ((Finsupp.single w₂ c₂).sum _)
          rw [sfMul_single, Finsupp.sum_single_index (by simp),
            Finsupp.sum_single_index (by simp), sf2Mul_single]
          by_cases h1 : (w₁.1 ++ w₂.1).Nodup
          · simp only [h1, List.nil_append, ↓reduceDIte]
            rw [Finsupp.sum_single_index (by simp)]
          · simp only [h1, List.nil_append, ↓reduceDIte, Finsupp.sum_zero_index])

private lemma sfInlRaw_single {q : ℕ} (w : SFWord q) (c : ℚ) :
    sfInlRaw (Finsupp.single w c) = Finsupp.single ⟨w.1, [], by simpa using w.2⟩ c := by
  change (Finsupp.single w c).sum _ = _; rw [Finsupp.sum_single_index (by simp)]

private lemma sfInrRaw_single {q : ℕ} (w : SFWord q) (c : ℚ) :
    sfInrRaw (Finsupp.single w c) = Finsupp.single ⟨[], w.1, by simpa using w.2⟩ c := by
  change (Finsupp.single w c).sum _ = _; rw [Finsupp.sum_single_index (by simp)]

private lemma sfInlRaw_gen {q : ℕ} (a : Fin q) :
    sfInlRaw (sfGenRaw a) = Finsupp.single ⟨[a], [], List.nodup_singleton a⟩ 1 :=
  sfInlRaw_single ⟨[a], List.nodup_singleton a⟩ 1

private lemma sfInrRaw_gen {q : ℕ} (a : Fin q) :
    sfInrRaw (sfGenRaw a) = Finsupp.single ⟨[], [a], List.nodup_singleton a⟩ 1 :=
  sfInrRaw_single ⟨[a], List.nodup_singleton a⟩ 1

private lemma commute_sfInlRaw_sfInrRaw {q : ℕ} (f g : SFAlgRaw q) :
    Commute (sfInlRaw f) (sfInrRaw g) := by
  change sf2Mul (sfInlRaw f) (sfInrRaw g) = sf2Mul (sfInrRaw g) (sfInlRaw f)
  induction f using Finsupp.induction_linear with
  | zero => simp [sf2Mul_zero_left, sf2Mul_zero_right]
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, sf2Mul_add_left, sf2Mul_add_right, ih₁, ih₂]
  | single w₁ c₁ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [sf2Mul_zero_left, sf2Mul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => simp [map_add, sf2Mul_add_left, sf2Mul_add_right, ih₁, ih₂]
    | single w₂ c₂ =>
      rw [sfInlRaw_single, sfInrRaw_single, sf2Mul_single, sf2Mul_single]
      simp [mul_comm]

/-- Coproduct on a word `w : List (Fin q)` defined recursively by
`Δ([]) = 1`, `Δ(a :: v) = (X_a ⊗ 1 + 1 ⊗ X_a) * Δ(v)`. -/
private def sfCoprodListRaw {q : ℕ} : List (Fin q) → SFAlg2Raw q
  | [] => 1
  | a :: v => (sfInlRaw (sfGenRaw a) + sfInrRaw (sfGenRaw a)) * sfCoprodListRaw v

private lemma sfCoprodList_append {q : ℕ} (w₁ w₂ : List (Fin q)) :
    sfCoprodListRaw (w₁ ++ w₂) = sfCoprodListRaw w₁ * sfCoprodListRaw w₂ := by
  induction w₁ with
  | nil => simp [sfCoprodListRaw]
  | cons a w₁ ih => simp [sfCoprodListRaw, ih, mul_assoc]

private lemma sfCoprodList_support_letters {q : ℕ} (w : List (Fin q)) :
    ∀ p ∈ (sfCoprodListRaw w).support, ∀ a ∈ w, a ∈ p.fst ∨ a ∈ p.snd := by
  induction w with
  | nil => intro p _ a ha; simp at ha
  | cons b v ih =>
    intro p hp a ha
    rw [sfCoprodListRaw, add_mul] at hp
    have hmem : p ∈ (sfInlRaw (sfGenRaw b) * sfCoprodListRaw v).support ∨
        p ∈ (sfInrRaw (sfGenRaw b) * sfCoprodListRaw v).support :=
      Finset.mem_union.mp (Finsupp.support_add hp)
    have hstep : ∀ (left : Bool),
        p ∈ ((if left then sfInlRaw (sfGenRaw b) else sfInrRaw (sfGenRaw b)) *
          sfCoprodListRaw v).support →
        a ∈ b :: v → a ∈ p.fst ∨ a ∈ p.snd := by
      intro left hsupp ha'
      have hex : ∃ p' ∈ (sfCoprodListRaw v).support,
          if left then p.fst = b :: p'.fst ∧ p.snd = p'.snd
          else p.fst = p'.fst ∧ p.snd = b :: p'.snd := by
        cases left
        · simp only [Bool.false_eq_true, ↓reduceIte, sf2Mul_eq, sfInrRaw_gen] at hsupp ⊢
          dsimp [sf2Mul] at hsupp
          rw [Finsupp.sum_single_index (by simp)] at hsupp
          by_contra hnone
          push Not at hnone
          refine Finsupp.mem_support_iff.mp hsupp ?_
          rw [Finsupp.sum_apply]
          refine Finset.sum_eq_zero fun p' hp' => ?_
          dsimp only
          split_ifs with hnd
          · refine Finsupp.single_eq_of_ne fun h => ?_
            exact hnone p' hp' (by simpa using congrArg SFWord2.fst h)
              (by simpa using congrArg SFWord2.snd h)
          · rfl
        · simp only [↓reduceIte, sf2Mul_eq, sfInlRaw_gen] at hsupp ⊢
          dsimp [sf2Mul] at hsupp
          rw [Finsupp.sum_single_index (by simp)] at hsupp
          by_contra hnone
          push Not at hnone
          refine Finsupp.mem_support_iff.mp hsupp ?_
          rw [Finsupp.sum_apply]
          refine Finset.sum_eq_zero fun p' hp' => ?_
          dsimp only
          split_ifs with hnd
          · refine Finsupp.single_eq_of_ne fun h => ?_
            exact hnone p' hp' (by simpa using congrArg SFWord2.fst h)
              (by simpa using congrArg SFWord2.snd h)
          · rfl
      rcases hex with ⟨p', hp', hEq⟩
      cases left
      · simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        rcases List.mem_cons.mp ha' with rfl | hav
        · exact Or.inr (by rw [hEq.2]; exact List.mem_cons_self)
        · rcases ih p' hp' a hav with h1 | h2
          · exact Or.inl (hEq.1 ▸ h1)
          · exact Or.inr (hEq.2 ▸ List.mem_cons_of_mem _ h2)
      · simp only [↓reduceIte] at hEq
        rcases List.mem_cons.mp ha' with rfl | hav
        · exact Or.inl (by rw [hEq.1]; exact List.mem_cons_self)
        · rcases ih p' hp' a hav with h1 | h2
          · exact Or.inl (hEq.1 ▸ List.mem_cons_of_mem _ h1)
          · exact Or.inr (hEq.2 ▸ h2)
    rcases hmem with hL | hR
    · exact hstep true hL ha
    · exact hstep false hR ha

private lemma sfCoprodList_eq_zero_of_not_nodup {q : ℕ} {w : List (Fin q)} (h : ¬ w.Nodup) :
    sfCoprodListRaw w = 0 := by
  induction w with
  | nil => exact (h List.nodup_nil).elim
  | cons a v ih =>
    rw [List.nodup_cons] at h
    by_cases hav : a ∈ v
    · rw [sfCoprodListRaw, add_mul]
      have hL : sfInlRaw (sfGenRaw a) * sfCoprodListRaw v = 0 := by
        rw [sf2Mul_eq, sfInlRaw_gen]
        dsimp [sf2Mul]; rw [Finsupp.sum_single_index (by simp)]
        refine Finset.sum_eq_zero fun p hp => ?_
        have ha_in := sfCoprodList_support_letters v p hp a hav
        have hnotnd : ¬ (([a] ++ p.fst) ++ ([] ++ p.snd)).Nodup := by
          intro hnd
          rcases ha_in with h1 | h2
          · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).1).1 h1
          · exact (List.nodup_append.mp hnd).2.2 a (by simp) a (by simpa using h2) rfl
        dsimp only
        simp only [hnotnd, ↓reduceDIte]
      have hR : sfInrRaw (sfGenRaw a) * sfCoprodListRaw v = 0 := by
        rw [sf2Mul_eq, sfInrRaw_gen]
        dsimp [sf2Mul]; rw [Finsupp.sum_single_index (by simp)]
        refine Finset.sum_eq_zero fun p hp => ?_
        have ha_in := sfCoprodList_support_letters v p hp a hav
        have hnotnd : ¬ (([] ++ p.fst) ++ ([a] ++ p.snd)).Nodup := by
          intro hnd
          rcases ha_in with h1 | h2
          · exact (List.nodup_append.mp hnd).2.2 a (by simpa using h1) a (by simp) rfl
          · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h2
        dsimp only
        simp only [hnotnd, ↓reduceDIte]
      rw [hL, hR, add_zero]
    · have hv : ¬ v.Nodup := fun hnd => h ⟨hav, hnd⟩
      rw [sfCoprodListRaw, ih hv, mul_zero]

/-- Coproduct algebra homomorphism `Δ : SFAlgRaw q →ₐ[ℚ] SFAlg2Raw q`. -/
private def sfCoprodRaw {q : ℕ} : SFAlgRaw q →ₐ[ℚ] SFAlg2Raw q :=
  AlgHom.ofLinearMap
    { toFun := fun f => f.sum fun w c => c • sfCoprodListRaw w.1
      map_add' := fun f g => Finsupp.sum_add_index' (fun _ => by simp)
        (fun w c₁ c₂ => by rw [add_smul])
      map_smul' := fun r f => by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ =>
          rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
            Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
            smul_add, ih₁, ih₂]
        | single w c => simp [Finsupp.smul_single, mul_smul] }
    (by
      change (Finsupp.single (⟨[], List.nodup_nil⟩ : SFWord q) (1 : ℚ)).sum
        (fun w c => c • sfCoprodListRaw w.1) = 1
      rw [Finsupp.sum_single_index (by simp)]; simp [sfCoprodListRaw])
    (fun f g => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
      | single w₁ c₁ =>
        induction g using Finsupp.induction_linear with
        | zero => simp
        | add g₁ g₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
        | single w₂ c₂ =>
          change (sfMul (Finsupp.single w₁ c₁) (Finsupp.single w₂ c₂)).sum
              (fun w c => c • sfCoprodListRaw w.1) =
            ((Finsupp.single w₁ c₁).sum (fun w c => c • sfCoprodListRaw w.1)) *
            ((Finsupp.single w₂ c₂).sum (fun w c => c • sfCoprodListRaw w.1))
          rw [sfMul_single, Finsupp.sum_single_index (by simp),
            Finsupp.sum_single_index (by simp), smul_mul_assoc, mul_smul_comm, smul_smul,
            ← sfCoprodList_append]
          split_ifs with hnd
          · simp
          · rw [sfCoprodList_eq_zero_of_not_nodup hnd, smul_zero, Finsupp.sum_zero_index])

private lemma sfCoprodRaw_single {q : ℕ} (w : SFWord q) (c : ℚ) :
    sfCoprodRaw (Finsupp.single w c) = c • sfCoprodListRaw w.1 := by
  change (Finsupp.single w c).sum (fun w c => c • sfCoprodListRaw w.1) = _
  rw [Finsupp.sum_single_index (by simp)]

/-- Reutenauer's antipode contraction `μS : SFAlg2Raw q →ₗ[ℚ] SFAlgRaw q` and
degree-antipode map `μDS : SFAlg2Raw q →ₗ[ℚ] SFAlgRaw q`. -/
private def sfMuS {q : ℕ} : SFAlg2Raw q →ₗ[ℚ] SFAlgRaw q where
  toFun f := f.sum fun p c =>
    Finsupp.single ⟨p.fst ++ p.snd.reverse, by
      have h := p.nodup
      rw [List.nodup_append] at h ⊢
      exact ⟨h.1, List.nodup_reverse.mpr h.2.1, fun a ha b hb =>
        h.2.2 a ha b (List.mem_reverse.mp hb)⟩⟩ (c * (-1 : ℚ) ^ p.snd.length)
  map_add' f g := Finsupp.sum_add_index' (fun _ => by simp)
    (fun p c₁ c₂ => by rw [add_mul, Finsupp.single_add])
  map_smul' r f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [add_mul, Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [add_mul, Finsupp.single_add]), smul_add, ih₁, ih₂]
    | single p c => simp [Finsupp.smul_single, mul_assoc]

private lemma sfMuS_single {q : ℕ} (p : SFWord2 q) (c : ℚ) :
    sfMuS (Finsupp.single p c) =
      Finsupp.single ⟨p.fst ++ p.snd.reverse, by
        have h := p.nodup
        rw [List.nodup_append] at h ⊢
        exact ⟨h.1, List.nodup_reverse.mpr h.2.1, fun a ha b hb =>
          h.2.2 a ha b (List.mem_reverse.mp hb)⟩⟩ (c * (-1 : ℚ) ^ p.snd.length) := by
  dsimp [sfMuS]; exact Finsupp.sum_single_index (by simp)

private def sfMuDS {q : ℕ} : SFAlg2Raw q →ₗ[ℚ] SFAlgRaw q where
  toFun f := f.sum fun p c =>
    Finsupp.single ⟨p.fst ++ p.snd.reverse, by
      have h := p.nodup
      rw [List.nodup_append] at h ⊢
      exact ⟨h.1, List.nodup_reverse.mpr h.2.1, fun a ha b hb =>
        h.2.2 a ha b (List.mem_reverse.mp hb)⟩⟩
      (c * (p.fst.length : ℚ) * (-1 : ℚ) ^ p.snd.length)
  map_add' f g := Finsupp.sum_add_index' (fun _ => by simp)
    (fun p c₁ c₂ => by rw [add_mul, add_mul, Finsupp.single_add])
  map_smul' r f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [add_mul, add_mul, Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [add_mul, add_mul, Finsupp.single_add]), smul_add, ih₁, ih₂]
    | single p c => simp [Finsupp.smul_single, mul_assoc]

private lemma sfMuDS_single {q : ℕ} (p : SFWord2 q) (c : ℚ) :
    sfMuDS (Finsupp.single p c) =
      Finsupp.single ⟨p.fst ++ p.snd.reverse, by
        have h := p.nodup
        rw [List.nodup_append] at h ⊢
        exact ⟨h.1, List.nodup_reverse.mpr h.2.1, fun a ha b hb =>
          h.2.2 a ha b (List.mem_reverse.mp hb)⟩⟩
        (c * (p.fst.length : ℚ) * (-1 : ℚ) ^ p.snd.length) := by
  dsimp [sfMuDS]; exact Finsupp.sum_single_index (by simp)

private lemma sfMuS_mul_inl {q : ℕ} (a : Fin q) (f : SFAlg2Raw q) :
    sfMuS (sfInlRaw (sfGenRaw a) * f) = sfGenRaw a * sfMuS f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [mul_add, map_add, ih₁, ih₂]
  | single p c =>
    rw [sf2Mul_eq, sfInlRaw_gen, sf2Mul_single, sfMul_eq, sfMuS_single]
    change sfMuS (if h : _ then _ else 0) =
      sfMul (Finsupp.single ⟨[a], List.nodup_singleton a⟩ 1) _
    rw [sfMul_single]
    have hiff : (([a] ++ p.fst) ++ ([] ++ p.snd)).Nodup ↔
        ([a] ++ (p.fst ++ p.snd.reverse)).Nodup := by
      simp only [List.nil_append, List.cons_append, List.nodup_cons,
        List.mem_append, List.mem_reverse]
      have hp := p.nodup
      have hpr : (p.fst ++ p.snd.reverse).Nodup := by
        rw [List.nodup_append] at hp ⊢
        exact ⟨hp.1, List.nodup_reverse.mpr hp.2.1, fun x hx y hy =>
          hp.2.2 x hx y (List.mem_reverse.mp hy)⟩
      simp [hp, hpr]
    by_cases h1 : (([a] ++ p.fst) ++ ([] ++ p.snd)).Nodup
    · simp only [h1, hiff.mp h1, ↓reduceDIte]
      rw [sfMuS_single]
      simp [one_mul]
    · simp only [h1, mt hiff.mpr h1, ↓reduceDIte, map_zero]

private lemma sfMuS_mul_inr {q : ℕ} (a : Fin q) (f : SFAlg2Raw q) :
    sfMuS (sfInrRaw (sfGenRaw a) * f) = -(sfMuS f * sfGenRaw a) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [mul_add, add_mul, map_add, ih₁, ih₂]; abel
  | single p c =>
    rw [sf2Mul_eq, sfInrRaw_gen, sf2Mul_single, sfMul_eq, sfMuS_single]
    change sfMuS (if h : _ then _ else 0) =
      -(sfMul _ (Finsupp.single ⟨[a], List.nodup_singleton a⟩ 1))
    rw [sfMul_single]
    have hiff : (([] ++ p.fst) ++ ([a] ++ p.snd)).Nodup ↔
        ((p.fst ++ p.snd.reverse) ++ [a]).Nodup := by
      have hp : List.Perm (([] ++ p.fst) ++ ([a] ++ p.snd))
          ((p.fst ++ p.snd.reverse) ++ [a]) := by
        simp only [List.nil_append, List.singleton_append]
        exact (List.Perm.append_left p.fst ((List.perm_append_singleton a p.snd).symm.trans
          (List.Perm.append_right [a] (List.reverse_perm p.snd).symm))).trans
          (by simp [List.append_assoc])
      exact hp.nodup_iff
    by_cases h1 : (([] ++ p.fst) ++ ([a] ++ p.snd)).Nodup
    · simp only [h1, hiff.mp h1, ↓reduceDIte, sfMuS_single, ← Finsupp.single_neg]
      have hlen : ([a] ++ p.snd).length = p.snd.length + 1 := by simp
      have hrev : ([] ++ p.fst ++ ([a] ++ p.snd).reverse) = (p.fst ++ p.snd.reverse) ++ [a] := by
        simp [List.append_assoc]
      rw [hlen, pow_succ]
      have hval : 1 * c * ((-1 : ℚ) ^ p.snd.length * -1) = -(c * (-1 : ℚ) ^ p.snd.length * 1) := by
        ring
      rw [hval]
      congr 1
      exact Subtype.ext hrev
    · simp only [h1, mt hiff.mpr h1, ↓reduceDIte, map_zero, neg_zero]

private lemma sfMuDS_mul_inl {q : ℕ} (a : Fin q) (f : SFAlg2Raw q) :
    sfMuDS (sfInlRaw (sfGenRaw a) * f) = sfGenRaw a * sfMuDS f + sfGenRaw a * sfMuS f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [mul_add, map_add, ih₁, ih₂]; abel
  | single p c =>
    rw [sf2Mul_eq, sfInlRaw_gen, sf2Mul_single, sfMul_eq, sfMul_eq, sfMuDS_single, sfMuS_single]
    change sfMuDS (if h : _ then _ else 0) =
      sfMul (Finsupp.single ⟨[a], List.nodup_singleton a⟩ 1) _ +
      sfMul (Finsupp.single ⟨[a], List.nodup_singleton a⟩ 1) _
    rw [sfMul_single, sfMul_single]
    have hiff : (([a] ++ p.fst) ++ ([] ++ p.snd)).Nodup ↔
        ([a] ++ (p.fst ++ p.snd.reverse)).Nodup := by
      simp only [List.nil_append, List.cons_append, List.nodup_cons,
        List.mem_append, List.mem_reverse]
      have hp := p.nodup
      have hpr : (p.fst ++ p.snd.reverse).Nodup := by
        rw [List.nodup_append] at hp ⊢
        exact ⟨hp.1, List.nodup_reverse.mpr hp.2.1, fun x hx y hy =>
          hp.2.2 x hx y (List.mem_reverse.mp hy)⟩
      simp [hp, hpr]
    by_cases h1 : (([a] ++ p.fst) ++ ([] ++ p.snd)).Nodup
    · simp only [h1, hiff.mp h1, ↓reduceDIte, sfMuDS_single, ← Finsupp.single_add]
      have hlen : (([a] ++ p.fst).length : ℚ) = (p.fst.length : ℚ) + 1 := by simp
      rw [hlen]
      have hval : 1 * c * ((p.fst.length : ℚ) + 1) * (-1 : ℚ) ^ ([] ++ p.snd).length =
          1 * (c * (p.fst.length : ℚ) * (-1 : ℚ) ^ p.snd.length) +
          1 * (c * (-1 : ℚ) ^ p.snd.length) := by simp; ring
      rw [hval]
      congr 1
    · simp only [h1, mt hiff.mpr h1, ↓reduceDIte, map_zero, add_zero]

private lemma sfMuDS_mul_inr {q : ℕ} (a : Fin q) (f : SFAlg2Raw q) :
    sfMuDS (sfInrRaw (sfGenRaw a) * f) = -(sfMuDS f * sfGenRaw a) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [mul_add, add_mul, map_add, ih₁, ih₂]; abel
  | single p c =>
    rw [sf2Mul_eq, sfInrRaw_gen, sf2Mul_single, sfMul_eq, sfMuDS_single]
    change sfMuDS (if h : _ then _ else 0) =
      -(sfMul _ (Finsupp.single ⟨[a], List.nodup_singleton a⟩ 1))
    rw [sfMul_single]
    have hiff : (([] ++ p.fst) ++ ([a] ++ p.snd)).Nodup ↔
        ((p.fst ++ p.snd.reverse) ++ [a]).Nodup := by
      have hp : List.Perm (([] ++ p.fst) ++ ([a] ++ p.snd))
          ((p.fst ++ p.snd.reverse) ++ [a]) := by
        simp only [List.nil_append, List.singleton_append]
        exact (List.Perm.append_left p.fst ((List.perm_append_singleton a p.snd).symm.trans
          (List.Perm.append_right [a] (List.reverse_perm p.snd).symm))).trans
          (by simp [List.append_assoc])
      exact hp.nodup_iff
    by_cases h1 : (([] ++ p.fst) ++ ([a] ++ p.snd)).Nodup
    · simp only [h1, hiff.mp h1, ↓reduceDIte, sfMuDS_single, ← Finsupp.single_neg]
      have hlen : ([a] ++ p.snd).length = p.snd.length + 1 := by simp
      have hrev : ([] ++ p.fst ++ ([a] ++ p.snd).reverse) = (p.fst ++ p.snd.reverse) ++ [a] := by
        simp [List.append_assoc]
      rw [hlen, pow_succ]
      have hval : 1 * c * (([] ++ p.fst).length : ℚ) * ((-1 : ℚ) ^ p.snd.length * -1) =
          -(c * (p.fst.length : ℚ) * (-1 : ℚ) ^ p.snd.length * 1) := by simp
      rw [hval]
      congr 1
      exact Subtype.ext hrev
    · simp only [h1, mt hiff.mpr h1, ↓reduceDIte, map_zero, neg_zero]

/-- Antipode axiom `sfMuS (sfCoprodListRaw w) = if w = [] then 1 else 0`. -/
private lemma sfMuS_sfCoprodList {q : ℕ} (w : List (Fin q)) :
    sfMuS (sfCoprodListRaw w) = if w = [] then 1 else 0 := by
  induction w with
  | nil =>
    rw [sfCoprodListRaw]
    simp only [↓reduceIte]
    change sfMuS (Finsupp.single ⟨[], [], List.nodup_nil⟩ 1) =
      Finsupp.single ⟨[], List.nodup_nil⟩ 1
    rw [sfMuS_single]; simp
  | cons a v ih =>
    rw [sfCoprodListRaw, add_mul, map_add, sfMuS_mul_inl, sfMuS_mul_inr, ih]
    simp only [List.cons_ne_nil, ↓reduceIte]
    split_ifs <;> simp

/-- Reutenauer recursion: for nonempty `w = a :: v`, `sfMuDS (Δ(a :: v)) = [X_a, sfMuDS (Δ v)]`. -/
private lemma sfMuDS_sfCoprodList_cons {q : ℕ} (a : Fin q) (v : List (Fin q)) (hv : v ≠ []) :
    sfMuDS (sfCoprodListRaw (a :: v)) =
      sfGenRaw a * sfMuDS (sfCoprodListRaw v) - sfMuDS (sfCoprodListRaw v) * sfGenRaw a := by
  rw [sfCoprodListRaw, add_mul, map_add, sfMuDS_mul_inl, sfMuDS_mul_inr, sfMuS_sfCoprodList v]
  simp [hv, sub_eq_add_neg]

private lemma sfMuDS_sfCoprodList_singleton {q : ℕ} (a : Fin q) :
    sfMuDS (sfCoprodListRaw [a]) = sfGenRaw a := by
  rw [sfCoprodListRaw, add_mul, map_add, sfMuDS_mul_inl, sfMuDS_mul_inr, sfMuS_sfCoprodList []]
  have h0 : sfMuDS (sfCoprodListRaw ([] : List (Fin q))) = 0 := by
    change sfMuDS (Finsupp.single ⟨[], [], List.nodup_nil⟩ 1) = 0
    rw [sfMuDS_single]; simp
  simp [h0]

/-- Degree operator `sfDeg : SFAlgRaw q →ₗ[ℚ] SFAlgRaw q` scaling `w` by `w.length`. -/
private def sfDeg {q : ℕ} : SFAlgRaw q →ₗ[ℚ] SFAlgRaw q where
  toFun f := f.sum fun w c => Finsupp.single w (c * (w.1.length : ℚ))
  map_add' f g := Finsupp.sum_add_index' (fun _ => by simp)
    (fun w c₁ c₂ => by rw [add_mul, Finsupp.single_add])
  map_smul' r f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [add_mul, Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [add_mul, Finsupp.single_add]), smul_add, ih₁, ih₂]
    | single w c => simp [Finsupp.smul_single, mul_assoc]

private lemma sfDeg_single {q : ℕ} (w : SFWord q) (c : ℚ) :
    sfDeg (Finsupp.single w c) = Finsupp.single w (c * (w.1.length : ℚ)) := by
  dsimp [sfDeg]; exact Finsupp.sum_single_index (by simp)

/-- Primitive element theorem: if `Δ u = u ⊗ 1 + 1 ⊗ u`, then `sfMuDS (Δ u) = sfDeg u`. -/
private lemma sfMuDS_of_primitive {q : ℕ} {u : SFAlgRaw q}
    (hu : sfCoprodRaw u = sfInlRaw u + sfInrRaw u) :
    sfMuDS (sfCoprodRaw u) = sfDeg u := by
  have hL : ∀ f : SFAlgRaw q, sfMuDS (sfInlRaw f) = sfDeg f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single w c => rw [sfInlRaw_single, sfMuDS_single, sfDeg_single]; simp
  have hR : ∀ f : SFAlgRaw q, sfMuDS (sfInrRaw f) = 0 := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single w c => rw [sfInrRaw_single, sfMuDS_single]; simp
  rw [hu, map_add, hL u, hR u, add_zero]

/-- Evaluation linear map `sfEval x : SFAlgRaw q →ₗ[ℚ] QubitOp n` sending a `Nodup` word `w`
to `(w.map x).prod`. -/
private def sfEval {n q : ℕ} (x : Fin q → QubitOp n) : SFAlgRaw q →ₗ[ℚ] QubitOp n where
  toFun f := f.sum fun w c => c • (w.1.map x).prod
  map_add' f g := Finsupp.sum_add_index' (fun _ => by simp)
    (fun w c₁ c₂ => by rw [add_smul])
  map_smul' r f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
        smul_add, ih₁, ih₂]
    | single w c => simp [Finsupp.smul_single, mul_smul]

private lemma sfEval_single {n q : ℕ} (x : Fin q → QubitOp n) (w : SFWord q) (c : ℚ) :
    sfEval x (Finsupp.single w c) = c • (w.1.map x).prod := by
  dsimp [sfEval]; exact Finsupp.sum_single_index (by simp)

/-- Support words of `sfMuDS (sfCoprodListRaw w)` have all letters in `w` and length `w.length`. -/
private lemma sfMuDS_sfCoprodList_support {q : ℕ} (w : List (Fin q)) :
    ∀ u ∈ (sfMuDS (sfCoprodListRaw w)).support,
      (∀ b ∈ u.1, b ∈ w) ∧ u.1.length = w.length := by
  have hsub : ∀ v : List (Fin q), ∀ p' ∈ (sfCoprodListRaw v).support,
      (∀ c, c ∈ p'.fst ∨ c ∈ p'.snd → c ∈ v) ∧ p'.fst.length + p'.snd.length = v.length := by
    intro v
    induction v with
    | nil =>
      intro p' hp'
      change p' ∈ (Finsupp.single (⟨[], [], List.nodup_nil⟩ : SFWord2 q) (1 : ℚ)).support at hp'
      have h1 : p' = ⟨[], [], List.nodup_nil⟩ := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hp' (Finsupp.single_eq_of_ne hne)
      subst h1; exact ⟨fun _ hc => by simp at hc, rfl⟩
    | cons a v' ih' =>
      intro p' hp'
      rw [sfCoprodListRaw, add_mul] at hp'
      rcases Finset.mem_union.mp (Finsupp.support_add hp') with hL | hR
      · have hex : ∃ p'' ∈ (sfCoprodListRaw v').support,
            p'.fst = a :: p''.fst ∧ p'.snd = p''.snd := by
          by_contra hnone
          push Not at hnone
          have h0 : (sfInlRaw (sfGenRaw a) * sfCoprodListRaw v') p' = 0 := by
            rw [sf2Mul_eq, sfInlRaw_gen]
            dsimp [sf2Mul]; rw [Finsupp.sum_single_index (by simp), Finsupp.sum_apply]
            refine Finset.sum_eq_zero fun p'' hp'' => ?_
            dsimp only
            split_ifs with hnd
            · refine Finsupp.single_eq_of_ne fun h => ?_
              exact hnone p'' hp'' (by simpa using congrArg SFWord2.fst h)
                (by simpa using congrArg SFWord2.snd h)
            · rfl
          exact Finsupp.mem_support_iff.mp hL h0
        rcases hex with ⟨p'', hp'', hEq1, hEq2⟩
        rcases ih' p'' hp'' with ⟨hmem, hlen⟩
        rw [hEq1, hEq2]
        refine ⟨fun c hc => ?_, by simp; omega⟩
        rcases hc with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem c (Or.inl h1'))
        · exact List.mem_cons_of_mem _ (hmem c (Or.inr h2))
      · have hex : ∃ p'' ∈ (sfCoprodListRaw v').support,
            p'.fst = p''.fst ∧ p'.snd = a :: p''.snd := by
          by_contra hnone
          push Not at hnone
          have h0 : (sfInrRaw (sfGenRaw a) * sfCoprodListRaw v') p' = 0 := by
            rw [sf2Mul_eq, sfInrRaw_gen]
            dsimp [sf2Mul]; rw [Finsupp.sum_single_index (by simp), Finsupp.sum_apply]
            refine Finset.sum_eq_zero fun p'' hp'' => ?_
            dsimp only
            split_ifs with hnd
            · refine Finsupp.single_eq_of_ne fun h => ?_
              exact hnone p'' hp'' (by simpa using congrArg SFWord2.fst h)
                (by simpa using congrArg SFWord2.snd h)
            · rfl
          exact Finsupp.mem_support_iff.mp hR h0
        rcases hex with ⟨p'', hp'', hEq1, hEq2⟩
        rcases ih' p'' hp'' with ⟨hmem, hlen⟩
        rw [hEq1, hEq2]
        refine ⟨fun c hc => ?_, by simp; omega⟩
        rcases hc with h1 | h2
        · exact List.mem_cons_of_mem _ (hmem c (Or.inl h1))
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem c (Or.inr h2'))
  intro u hu
  have hsupp_in : ∃ p ∈ (sfCoprodListRaw w).support, u.1 = p.fst ++ p.snd.reverse := by
    by_contra hnone
    have h0 : (sfMuDS (sfCoprodListRaw w)) u = 0 := by
      have hsum : sfMuDS (sfCoprodListRaw w) =
          (sfCoprodListRaw w).sum fun p c =>
            Finsupp.single ⟨p.fst ++ p.snd.reverse, by
              have h := p.nodup
              rw [List.nodup_append] at h ⊢
              exact ⟨h.1, List.nodup_reverse.mpr h.2.1, fun a ha b hb =>
                h.2.2 a ha b (List.mem_reverse.mp hb)⟩⟩
              (c * (p.fst.length : ℚ) * (-1 : ℚ) ^ p.snd.length) := rfl
      rw [hsum, Finsupp.sum_apply]
      refine Finset.sum_eq_zero fun p hp => ?_
      refine Finsupp.single_eq_of_ne fun h => hnone ⟨p, hp, congrArg Subtype.val h⟩
    exact Finsupp.mem_support_iff.mp hu h0
  rcases hsupp_in with ⟨p, hp, hEq⟩
  rcases hsub w p hp with ⟨hmem, hlen⟩
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [hEq, List.mem_append, List.mem_reverse] at hb
    exact hmem b hb
  · rw [hEq, List.length_append, List.length_reverse]; exact hlen

private lemma sfEval_sfGen_mul {n q : ℕ} (x : Fin q → QubitOp n) (a : Fin q) (f : SFAlgRaw q)
    (hf : ∀ u ∈ f.support, a ∉ u.1) :
    sfEval x (sfGenRaw a * f) = x a * sfEval x f ∧
    sfEval x (f * sfGenRaw a) = sfEval x f * x a := by
  have hgen : ∀ (g : SFAlgRaw q), (∀ u ∈ g.support, a ∉ u.1) →
      sfEval x (sfGenRaw a * g) = x a * sfEval x g ∧
      sfEval x (g * sfGenRaw a) = sfEval x g * x a := by
    intro g hg
    have hsum : g = ∑ u ∈ g.support, Finsupp.single u (g u) := (Finsupp.sum_single g).symm
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    constructor
    · rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have ha : a ∉ u.1 := hg u hu
      have hnd : ([a] ++ u.1).Nodup := by simpa [List.nodup_cons, ha] using u.2
      rw [sfMul_eq]
      change sfEval x (sfMul (Finsupp.single ⟨[a], List.nodup_singleton a⟩ 1)
        (Finsupp.single u (g u))) = x a * sfEval x (Finsupp.single u (g u))
      rw [sfMul_single]
      simp only [hnd, ↓reduceDIte, one_mul, sfEval_single]
      simp
    · rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have ha : a ∉ u.1 := hg u hu
      have hnd : (u.1 ++ [a]).Nodup := by
        rw [List.nodup_append]; exact ⟨u.2, List.nodup_singleton a, fun y hy _ hb =>
          by rw [List.mem_singleton.mp hb]; intro h; exact ha (h ▸ hy)⟩
      rw [sfMul_eq]
      change sfEval x (sfMul (Finsupp.single u (g u))
        (Finsupp.single ⟨[a], List.nodup_singleton a⟩ 1)) = sfEval x (Finsupp.single u (g u)) * x a
      rw [sfMul_single]
      simp only [hnd, ↓reduceDIte, mul_one, sfEval_single]
      simp
  exact hgen f hf

/-- Evaluating Reutenauer's operator on any `Nodup` word produces `rightIterComm`! -/
private lemma sfEval_sfMuDS_sfCoprodList {n q : ℕ} (x : Fin q → QubitOp n) :
    ∀ (m : ℕ) (f : Fin m → Fin q), (List.ofFn f).Nodup → 1 ≤ m →
      sfEval x (sfMuDS (sfCoprodListRaw (List.ofFn f))) = rightIterComm m (fun k => x (f k)) := by
  intro m
  induction m with
  | zero => intro _ _ hm; omega
  | succ m ih =>
    intro f hnd _
    cases m with
    | zero =>
      have hlist : List.ofFn f = [f 0] := by simp [List.ofFn_succ]
      rw [hlist, sfMuDS_sfCoprodList_singleton, rightIterComm_one]
      change sfEval x (Finsupp.single ⟨[f 0], List.nodup_singleton (f 0)⟩ (1 : ℚ)) = x (f 0)
      rw [sfEval_single]; simp
    | succ m =>
      rw [List.ofFn_succ] at hnd ⊢
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd'⟩
      have hne : List.ofFn (fun i : Fin (m + 1) => f i.succ) ≠ [] := by simp
      rw [sfMuDS_sfCoprodList_cons (f 0) _ hne, map_sub]
      have hdisj :
          ∀ u ∈ (sfMuDS (sfCoprodListRaw (List.ofFn fun i : Fin (m + 1) => f i.succ))).support,
          f 0 ∉ u.1 := fun u hu hmem =>
        hnotmem ((sfMuDS_sfCoprodList_support _ u hu).1 (f 0) hmem)
      have hmul := sfEval_sfGen_mul x (f 0) _ hdisj
      rw [hmul.1, hmul.2, ih (fun i => f i.succ) hnd' (Nat.succ_pos m), rightIterComm_succ_succ,
        Ring.lie_def]

/-- Full-length squarefree word associated to a permutation `σ : Equiv.Perm (Fin q)`. -/
def permWord {q : ℕ} (σ : Equiv.Perm (Fin q)) : SFWord q :=
  ⟨List.ofFn σ, List.nodup_ofFn.mpr σ.injective⟩

/-- Underlying list of `permWord σ`. -/
lemma permWord_val {q : ℕ} (σ : Equiv.Perm (Fin q)) : (permWord σ).1 = List.ofFn σ := by rfl

private lemma permWord_injective {q : ℕ} : Function.Injective (@permWord q) := by
  intro σ₁ σ₂ h
  have hv := congrArg Subtype.val h
  ext k
  have hk := congrArg (fun l : List (Fin q) => l[k.1]?) hv
  exact congrArg Fin.val (by simpa [permWord] using hk)

private lemma exists_permWord_of_length {q : ℕ} (w : SFWord q) (hw : w.1.length = q) :
    ∃ σ : Equiv.Perm (Fin q), permWord σ = w := by
  let f : Fin q → Fin q := fun k => w.1[k.1]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff w.2).mp hij)
  let σ : Equiv.Perm (Fin q) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, Subtype.ext ?_⟩
  refine List.ext_getElem (by simp [permWord, hw]) fun k h1 h2 => ?_
  simp [permWord, σ, f]

/-- Projection of `SFAlgRaw q` onto full-length (`length = q`) words. -/
private def sfProjFullRaw (q : ℕ) : SFAlgRaw q →ₗ[ℚ] SFAlgRaw q where
  toFun f := f.sum fun w c => if w.1.length = q then Finsupp.single w c else 0
  map_add' f g := Finsupp.sum_add_index' (fun _ => by simp)
    (fun w c₁ c₂ => by split_ifs <;> simp [Finsupp.single_add])
  map_smul' r f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by split_ifs <;> simp [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by split_ifs <;> simp [Finsupp.single_add]), smul_add, ih₁, ih₂]
    | single w c =>
      dsimp only [RingHom.id_apply]
      rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      split_ifs <;> simp [Finsupp.smul_single]

private lemma sfProjFullRaw_single {q : ℕ} (w : SFWord q) (c : ℚ) :
    sfProjFullRaw q (Finsupp.single w c) = if w.1.length = q then Finsupp.single w c else 0 := by
  dsimp [sfProjFullRaw]; exact Finsupp.sum_single_index (by simp)

private lemma sfProjFullRaw_apply {q : ℕ} (f : SFAlgRaw q) (u : SFWord q) :
    sfProjFullRaw q f u = if u.1.length = q then f u else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Finsupp.add_apply, ih₁, ih₂, Finsupp.add_apply]
    split_ifs <;> simp
  | single w c =>
    rw [sfProjFullRaw_single]
    by_cases h : w = u
    · subst h; split_ifs <;> simp
    · split_ifs <;> simp [Finsupp.single_eq_of_ne (Ne.symm h)]

private lemma sfProjFullRaw_eq_sum_perm {q : ℕ} (f : SFAlgRaw q) :
    sfProjFullRaw q f = ∑ σ : Equiv.Perm (Fin q), Finsupp.single (permWord σ) (f (permWord σ)) := by
  ext u
  have hsum_apply : ∀ (s : Finset (Equiv.Perm (Fin q))) (g : Equiv.Perm (Fin q) → SFAlgRaw q),
      (∑ σ ∈ s, g σ) u = ∑ σ ∈ s, g σ u := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  rw [sfProjFullRaw_apply, hsum_apply]
  by_cases hu : u.1.length = q
  · simp only [hu, ↓reduceIte]
    rcases exists_permWord_of_length u hu with ⟨σ₀, hσ₀⟩
    rw [Finset.sum_eq_single σ₀]
    · rw [hσ₀, Finsupp.single_eq_same]
    · intro σ _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (permWord_injective (h.symm.trans hσ₀.symm)))
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hu, ↓reduceIte]
    refine (Finset.sum_eq_zero fun σ _ => ?_).symm
    refine Finsupp.single_eq_of_ne fun h => hu ?_
    have := congrArg (fun v : SFWord q => v.1.length) h
    simpa [permWord] using this

private lemma sfProjFullRaw_sfDeg {q : ℕ} (f : SFAlgRaw q) :
    sfProjFullRaw q (sfDeg f) = (q : ℚ) • sfProjFullRaw q f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, smul_add, ih₁, ih₂]
  | single w c =>
    rw [sfDeg_single, sfProjFullRaw_single, sfProjFullRaw_single]
    split_ifs with hl
    · simp [hl, Finsupp.smul_single, mul_comm]
    · simp

private lemma sfProjFullRaw_sfMuDS_sfCoprodRaw {q : ℕ} (f : SFAlgRaw q) :
    sfProjFullRaw q (sfMuDS (sfCoprodRaw f)) = sfMuDS (sfCoprodRaw (sfProjFullRaw q f)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single w c =>
    rw [sfCoprodRaw_single, map_smul, map_smul, sfProjFullRaw_single]
    by_cases hw : w.1.length = q
    · simp only [hw, ↓reduceIte, sfCoprodRaw_single, map_smul]
      congr 1
      ext u
      rw [sfProjFullRaw_apply]
      by_cases hu : u.1.length = q
      · simp [hu]
      · simp only [hu, ↓reduceIte]
        by_contra hne
        have hmem : u ∈ (sfMuDS (sfCoprodListRaw w.1)).support :=
          Finsupp.mem_support_iff.mpr (Ne.symm hne)
        exact hu (((sfMuDS_sfCoprodList_support w.1 u hmem).2).trans hw)
    · simp only [hw, ↓reduceIte, map_zero]
      ext u
      rw [Finsupp.smul_apply, sfProjFullRaw_apply, Finsupp.zero_apply]
      split_ifs with hu
      · have h0 : (sfMuDS (sfCoprodListRaw w.1)) u = 0 := by
          by_contra hne
          have hmem : u ∈ (sfMuDS (sfCoprodListRaw w.1)).support := Finsupp.mem_support_iff.mpr hne
          exact hw (((sfMuDS_sfCoprodList_support w.1 u hmem).2).symm.trans hu)
        simp [h0]
      · simp

private lemma sf_dsw_primitive_full_raw {n q : ℕ} (hq : 1 ≤ q) (u : SFAlgRaw q)
    (hu : sfCoprodRaw u = sfInlRaw u + sfInrRaw u) (x : Fin q → QubitOp n) :
    (q : ℚ) • ∑ σ : Equiv.Perm (Fin q), u (permWord σ) • (List.ofFn fun k => x (σ k)).prod =
      ∑ σ : Equiv.Perm (Fin q), u (permWord σ) • rightIterComm q (fun k => x (σ k)) := by
  have h1 : sfMuDS (sfCoprodRaw u) = sfDeg u := sfMuDS_of_primitive hu
  have h2 := congrArg (sfProjFullRaw q) h1
  rw [sfProjFullRaw_sfMuDS_sfCoprodRaw, sfProjFullRaw_sfDeg] at h2
  have h3 := congrArg (sfEval x) h2
  rw [map_smul, sfProjFullRaw_eq_sum_perm] at h3
  have hRHS : sfEval x (∑ σ : Equiv.Perm (Fin q), Finsupp.single (permWord σ) (u (permWord σ))) =
      ∑ σ : Equiv.Perm (Fin q), u (permWord σ) • (List.ofFn fun k => x (σ k)).prod := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [sfEval_single]
    simp [permWord, List.map_ofFn, Function.comp_def]
  have hLHS : sfEval x (sfMuDS (sfCoprodRaw
      (∑ σ : Equiv.Perm (Fin q), Finsupp.single (permWord σ) (u (permWord σ))))) =
      ∑ σ : Equiv.Perm (Fin q), u (permWord σ) • rightIterComm q (fun k => x (σ k)) := by
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [sfCoprodRaw_single, map_smul, map_smul]
    exact congrArg (u (permWord σ) • ·)
      (sfEval_sfMuDS_sfCoprodList x q σ (permWord σ).2 hq)
  rw [hLHS, hRHS] at h3
  exact h3.symm

private lemma sfMul_coeff_raw {q : ℕ} (f g : SFAlgRaw q) (w : SFWord q) :
    sfMul f g w =
      ∑ a ∈ Finset.range (w.1.length + 1),
        f ⟨w.1.take a, (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).1⟩ *
        g ⟨w.1.drop a, (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).2.1⟩ := by
  induction f using Finsupp.induction_linear with
  | zero => simp [sfMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [sfMul_add_left, Finsupp.add_apply, ih₁, ih₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by rw [Finsupp.add_apply, add_mul]
  | single w₁ c₁ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [sfMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [sfMul_add_right, Finsupp.add_apply, ih₁, ih₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [Finsupp.add_apply, mul_add]
    | single w₂ c₂ =>
      rw [sfMul_single]
      by_cases hEq : w₁.1 ++ w₂.1 = w.1
      · have hnd : (w₁.1 ++ w₂.1).Nodup := hEq ▸ w.2
        simp only [hnd, ↓reduceDIte]
        have hsub : (⟨w₁.1 ++ w₂.1, hnd⟩ : SFWord q) = w := Subtype.ext hEq
        rw [hsub, Finsupp.single_eq_same]
        have hlen : w₁.1.length < w.1.length + 1 := by
          have := congrArg List.length hEq; rw [List.length_append] at this; omega
        rw [Finset.sum_eq_single w₁.1.length]
        · have ht : (⟨w.1.take w₁.1.length,
              (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).1⟩ : SFWord q) =
              w₁ := Subtype.ext (by dsimp only; rw [← hEq, List.take_left])
          have hd : (⟨w.1.drop w₁.1.length,
              (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).2.1⟩ : SFWord q) =
              w₂ := Subtype.ext (by dsimp only; rw [← hEq, List.drop_left])
          rw [ht, hd, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · intro a ha hne
          have hne_take : w₁ ≠ ⟨w.1.take a,
              (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).1⟩ := fun h => by
            have := congrArg (fun v : SFWord q => v.1.length) h
            rw [List.length_take, Nat.min_eq_left (by rw [Finset.mem_range] at ha; omega)] at this
            exact hne this.symm
          rw [Finsupp.single_eq_of_ne hne_take.symm, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr hlen) hnot
      · have hLHS : (if h : (w₁.1 ++ w₂.1).Nodup then
            Finsupp.single ⟨w₁.1 ++ w₂.1, h⟩ (c₁ * c₂) else 0) w = 0 := by
          split_ifs with hnd
          · exact Finsupp.single_eq_of_ne (fun h => hEq (congrArg Subtype.val h).symm)
          · rfl
        rw [hLHS]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ht : w₁.1 = w.1.take a
        · have hd : w₂ ≠ ⟨w.1.drop a,
              (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).2.1⟩ := fun h =>
            hEq (by rw [ht, congrArg Subtype.val h, List.take_append_drop])
          rw [Finsupp.single_eq_of_ne hd.symm, mul_zero]
        · have ht' : w₁ ≠ ⟨w.1.take a,
              (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).1⟩ :=
            fun h => ht (congrArg Subtype.val h)
          rw [Finsupp.single_eq_of_ne ht'.symm, zero_mul]

private lemma sfCoprodRaw_one_add_sfGenRaw {q : ℕ} (i : Fin q) :
    sfCoprodRaw (1 + sfGenRaw i) = (1 + sfInlRaw (sfGenRaw i)) * (1 + sfInrRaw (sfGenRaw i)) := by
  have hcop : sfCoprodRaw (1 + sfGenRaw i) = 1 + sfInlRaw (sfGenRaw i) + sfInrRaw (sfGenRaw i) := by
    rw [map_add, map_one]
    have hgen : sfCoprodRaw (sfGenRaw i) = sfInlRaw (sfGenRaw i) + sfInrRaw (sfGenRaw i) := by
      conv_lhs => rw [sfGenRaw, sfBasis, sfCoprodRaw_single]
      simp [sfCoprodListRaw]
    rw [hgen, add_assoc]
  have hprod0 : sfInlRaw (sfGenRaw i) * sfInrRaw (sfGenRaw i) = 0 := by
    rw [sf2Mul_eq, sfInlRaw_gen, sfInrRaw_gen, sf2Mul_single]
    simp
  rw [hcop, one_add_mul, mul_add, mul_one, hprod0, add_zero]
  abel

end SFAlgInternal

section PublicInterface

/-- Squarefree associative `ℚ`-algebra `SFAlg q` generated by `X_i` (`i : Fin q`) with
`X_i^2 = 0`. -/
@[ext]
structure SFAlg (q : ℕ) where
  /-- Underlying finitely supported function on squarefree words. -/
  toFinsupp : SFWord q →₀ ℚ

/-- Bivariate squarefree `ℚ`-algebra `SFAlg2 q` (`SFAlg q ⊗ SFAlg q` modulo repeated letters). -/
@[ext]
structure SFAlg2 (q : ℕ) where
  /-- Underlying finitely supported function on disjoint squarefree word pairs. -/
  toFinsupp : SFWord2 q →₀ ℚ

instance instRingSFAlg {q : ℕ} : Ring (SFAlg q) where
  zero := ⟨0⟩
  one := ⟨sfOne⟩
  add f g := ⟨f.toFinsupp + g.toFinsupp⟩
  neg f := ⟨-f.toFinsupp⟩
  sub f g := ⟨f.toFinsupp - g.toFinsupp⟩
  mul f g := ⟨sfMul f.toFinsupp g.toFinsupp⟩
  add_assoc a b c := SFAlg.ext (add_assoc _ _ _)
  zero_add a := SFAlg.ext (zero_add _)
  add_zero a := SFAlg.ext (add_zero _)
  nsmul n a := ⟨n • a.toFinsupp⟩
  nsmul_zero a := SFAlg.ext (zero_nsmul _)
  nsmul_succ n a := SFAlg.ext (succ_nsmul _ _)
  zsmul n a := ⟨n • a.toFinsupp⟩
  zsmul_zero' a := SFAlg.ext (zero_zsmul _)
  zsmul_succ' n a := SFAlg.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.toFinsupp = (n : ℤ) • a.toFinsupp + a.toFinsupp
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := SFAlg.ext (SubNegMonoid.zsmul_neg' n a.toFinsupp)
  neg_add_cancel a := SFAlg.ext (neg_add_cancel _)
  add_comm a b := SFAlg.ext (add_comm _ _)
  sub_eq_add_neg a b := SFAlg.ext (sub_eq_add_neg _ _)
  mul_assoc a b c := SFAlg.ext (sfMul_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_mul a := SFAlg.ext (sfMul_zero_left a.toFinsupp)
  mul_zero a := SFAlg.ext (sfMul_zero_right a.toFinsupp)
  left_distrib a b c := SFAlg.ext (sfMul_add_right a.toFinsupp b.toFinsupp c.toFinsupp)
  right_distrib a b c := SFAlg.ext (sfMul_add_left a.toFinsupp b.toFinsupp c.toFinsupp)
  one_mul a := SFAlg.ext (sfMul_one_left a.toFinsupp)
  mul_one a := SFAlg.ext (sfMul_one_right a.toFinsupp)

instance instModuleRatSFAlg {q : ℕ} : Module ℚ (SFAlg q) where
  smul r f := ⟨r • f.toFinsupp⟩
  one_smul f := SFAlg.ext (one_smul ℚ f.toFinsupp)
  mul_smul r s f := SFAlg.ext (mul_smul r s f.toFinsupp)
  smul_zero r := SFAlg.ext (smul_zero r)
  smul_add r f g := SFAlg.ext (smul_add r f.toFinsupp g.toFinsupp)
  add_smul r s f := SFAlg.ext (add_smul r s f.toFinsupp)
  zero_smul f := SFAlg.ext (zero_smul ℚ f.toFinsupp)

instance instAlgebraRatSFAlg {q : ℕ} : Algebra ℚ (SFAlg q) :=
  Algebra.ofModule (fun r f g => SFAlg.ext (sfMul_smul_left r f.toFinsupp g.toFinsupp))
    (fun r f g => SFAlg.ext (sfMul_smul_right r f.toFinsupp g.toFinsupp))

instance instRingSFAlg2 {q : ℕ} : Ring (SFAlg2 q) where
  zero := ⟨0⟩
  one := ⟨sf2One⟩
  add f g := ⟨f.toFinsupp + g.toFinsupp⟩
  neg f := ⟨-f.toFinsupp⟩
  sub f g := ⟨f.toFinsupp - g.toFinsupp⟩
  mul f g := ⟨sf2Mul f.toFinsupp g.toFinsupp⟩
  add_assoc a b c := SFAlg2.ext (add_assoc _ _ _)
  zero_add a := SFAlg2.ext (zero_add _)
  add_zero a := SFAlg2.ext (add_zero _)
  nsmul n a := ⟨n • a.toFinsupp⟩
  nsmul_zero a := SFAlg2.ext (zero_nsmul _)
  nsmul_succ n a := SFAlg2.ext (succ_nsmul _ _)
  zsmul n a := ⟨n • a.toFinsupp⟩
  zsmul_zero' a := SFAlg2.ext (zero_zsmul _)
  zsmul_succ' n a := SFAlg2.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.toFinsupp = (n : ℤ) • a.toFinsupp + a.toFinsupp
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := SFAlg2.ext (SubNegMonoid.zsmul_neg' n a.toFinsupp)
  neg_add_cancel a := SFAlg2.ext (neg_add_cancel _)
  add_comm a b := SFAlg2.ext (add_comm _ _)
  sub_eq_add_neg a b := SFAlg2.ext (sub_eq_add_neg _ _)
  mul_assoc a b c := SFAlg2.ext (sf2Mul_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_mul a := SFAlg2.ext (sf2Mul_zero_left a.toFinsupp)
  mul_zero a := SFAlg2.ext (sf2Mul_zero_right a.toFinsupp)
  left_distrib a b c := SFAlg2.ext (sf2Mul_add_right a.toFinsupp b.toFinsupp c.toFinsupp)
  right_distrib a b c := SFAlg2.ext (sf2Mul_add_left a.toFinsupp b.toFinsupp c.toFinsupp)
  one_mul a := SFAlg2.ext (sf2Mul_one_left a.toFinsupp)
  mul_one a := SFAlg2.ext (sf2Mul_one_right a.toFinsupp)

instance instModuleRatSFAlg2 {q : ℕ} : Module ℚ (SFAlg2 q) where
  smul r f := ⟨r • f.toFinsupp⟩
  one_smul f := SFAlg2.ext (one_smul ℚ f.toFinsupp)
  mul_smul r s f := SFAlg2.ext (mul_smul r s f.toFinsupp)
  smul_zero r := SFAlg2.ext (smul_zero r)
  smul_add r f g := SFAlg2.ext (smul_add r f.toFinsupp g.toFinsupp)
  add_smul r s f := SFAlg2.ext (add_smul r s f.toFinsupp)
  zero_smul f := SFAlg2.ext (zero_smul ℚ f.toFinsupp)

instance instAlgebraRatSFAlg2 {q : ℕ} : Algebra ℚ (SFAlg2 q) :=
  Algebra.ofModule (fun r f g => SFAlg2.ext (sf2Mul_smul_left r f.toFinsupp g.toFinsupp))
    (fun r f g => SFAlg2.ext (sf2Mul_smul_right r f.toFinsupp g.toFinsupp))

/-- Coefficient of a squarefree word `w` in `f : SFAlg q`. -/
def sfCoeff {q : ℕ} (f : SFAlg q) (w : SFWord q) : ℚ := f.toFinsupp w

/-- Generator `X_i` in `SFAlg q`. -/
def sfGen {q : ℕ} (i : Fin q) : SFAlg q := ⟨sfGenRaw i⟩

/-- Left inclusion `SFAlg q →ₐ[ℚ] SFAlg2 q` (`x ↦ x ⊗ 1`). -/
def sfInl {q : ℕ} : SFAlg q →ₐ[ℚ] SFAlg2 q :=
  let : Ring (SFAlgRaw q) := instRingSFAlgRaw
  let : Algebra ℚ (SFAlgRaw q) := instAlgebraRatSFAlgRaw
  let : Ring (SFAlg2Raw q) := instRingSFAlg2Raw
  let : Algebra ℚ (SFAlg2Raw q) := instAlgebraRatSFAlg2Raw
  { toFun := fun f => ⟨sfInlRaw f.toFinsupp⟩
    map_one' := SFAlg2.ext (map_one sfInlRaw)
    map_mul' := fun f g => SFAlg2.ext (map_mul sfInlRaw f.toFinsupp g.toFinsupp)
    map_zero' := SFAlg2.ext (map_zero sfInlRaw)
    map_add' := fun f g => SFAlg2.ext (map_add sfInlRaw f.toFinsupp g.toFinsupp)
    commutes' := fun r => SFAlg2.ext (sfInlRaw.commutes r) }

/-- Right inclusion `SFAlg q →ₐ[ℚ] SFAlg2 q` (`x ↦ 1 ⊗ x`). -/
def sfInr {q : ℕ} : SFAlg q →ₐ[ℚ] SFAlg2 q :=
  let : Ring (SFAlgRaw q) := instRingSFAlgRaw
  let : Algebra ℚ (SFAlgRaw q) := instAlgebraRatSFAlgRaw
  let : Ring (SFAlg2Raw q) := instRingSFAlg2Raw
  let : Algebra ℚ (SFAlg2Raw q) := instAlgebraRatSFAlg2Raw
  { toFun := fun f => ⟨sfInrRaw f.toFinsupp⟩
    map_one' := SFAlg2.ext (map_one sfInrRaw)
    map_mul' := fun f g => SFAlg2.ext (map_mul sfInrRaw f.toFinsupp g.toFinsupp)
    map_zero' := SFAlg2.ext (map_zero sfInrRaw)
    map_add' := fun f g => SFAlg2.ext (map_add sfInrRaw f.toFinsupp g.toFinsupp)
    commutes' := fun r => SFAlg2.ext (sfInrRaw.commutes r) }

/-- Coproduct homomorphism `Δ : SFAlg q →ₐ[ℚ] SFAlg2 q`. -/
def sfCoprod {q : ℕ} : SFAlg q →ₐ[ℚ] SFAlg2 q :=
  let : Ring (SFAlgRaw q) := instRingSFAlgRaw
  let : Algebra ℚ (SFAlgRaw q) := instAlgebraRatSFAlgRaw
  let : Ring (SFAlg2Raw q) := instRingSFAlg2Raw
  let : Algebra ℚ (SFAlg2Raw q) := instAlgebraRatSFAlg2Raw
  { toFun := fun f => ⟨sfCoprodRaw f.toFinsupp⟩
    map_one' := SFAlg2.ext (map_one sfCoprodRaw)
    map_mul' := fun f g => SFAlg2.ext (map_mul sfCoprodRaw f.toFinsupp g.toFinsupp)
    map_zero' := SFAlg2.ext (map_zero sfCoprodRaw)
    map_add' := fun f g => SFAlg2.ext (map_add sfCoprodRaw f.toFinsupp g.toFinsupp)
    commutes' := fun r => SFAlg2.ext (sfCoprodRaw.commutes r) }

lemma sfAlg_ext_coeff {q : ℕ} {f g : SFAlg q} (h : ∀ w, sfCoeff f w = sfCoeff g w) : f = g :=
  SFAlg.ext (Finsupp.ext h)

lemma sfCoeff_zero {q : ℕ} (w : SFWord q) : sfCoeff (0 : SFAlg q) w = 0 := by rfl

lemma sfCoeff_one {q : ℕ} (w : SFWord q) :
    sfCoeff (1 : SFAlg q) w = if w.1 = [] then 1 else 0 := by
  change (Finsupp.single (⟨[], List.nodup_nil⟩ : SFWord q) (1 : ℚ)) w = _
  by_cases h : w.1 = []
  · have hw : w = ⟨[], List.nodup_nil⟩ := Subtype.ext h
    subst hw; simp
  · have hw : (⟨[], List.nodup_nil⟩ : SFWord q) ≠ w := fun heq => h (congrArg Subtype.val heq).symm
    simp [h, Finsupp.single_eq_of_ne hw.symm]

lemma sfCoeff_add {q : ℕ} (f g : SFAlg q) (w : SFWord q) :
    sfCoeff (f + g) w = sfCoeff f w + sfCoeff g w := by rfl

lemma sfCoeff_sub {q : ℕ} (f g : SFAlg q) (w : SFWord q) :
    sfCoeff (f - g) w = sfCoeff f w - sfCoeff g w := by rfl

lemma sfCoeff_smul {q : ℕ} (r : ℚ) (f : SFAlg q) (w : SFWord q) :
    sfCoeff (r • f) w = r * sfCoeff f w := by rfl

lemma sfCoeff_sum {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SFAlg q) (w : SFWord q) :
    sfCoeff (∑ i ∈ s, f i) w = ∑ i ∈ s, sfCoeff (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sfCoeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, sfCoeff_add, ih, Finset.sum_insert ha]

lemma sfCoeff_gen {q : ℕ} (i : Fin q) (w : SFWord q) :
    sfCoeff (sfGen i) w = if w.1 = [i] then 1 else 0 := by
  change (Finsupp.single (⟨[i], List.nodup_singleton i⟩ : SFWord q) (1 : ℚ)) w = _
  by_cases h : w.1 = [i]
  · have hw : w = ⟨[i], List.nodup_singleton i⟩ := Subtype.ext h
    subst hw; simp
  · have hw : (⟨[i], List.nodup_singleton i⟩ : SFWord q) ≠ w :=
      fun heq => h (congrArg Subtype.val heq).symm
    simp [h, Finsupp.single_eq_of_ne hw.symm]

lemma sfCoeff_mul {q : ℕ} (f g : SFAlg q) (w : SFWord q) :
    sfCoeff (f * g) w =
      ∑ a ∈ Finset.range (w.1.length + 1),
        sfCoeff f ⟨w.1.take a,
          ((List.nodup_append (l₁ := w.1.take a) (l₂ := w.1.drop a)).mp
            (by rw [List.take_append_drop]; exact w.2)).1⟩ *
        sfCoeff g ⟨w.1.drop a,
          ((List.nodup_append (l₁ := w.1.take a) (l₂ := w.1.drop a)).mp
            (by rw [List.take_append_drop]; exact w.2)).2.1⟩ :=
  sfMul_coeff_raw f.toFinsupp g.toFinsupp w

lemma commute_sfInl_sfInr {q : ℕ} (f g : SFAlg q) : Commute (sfInl f) (sfInr g) := by
  let _ : Ring (SFAlgRaw q) := instRingSFAlgRaw
  let _ : Ring (SFAlg2Raw q) := instRingSFAlg2Raw
  exact SFAlg2.ext (commute_sfInlRaw_sfInrRaw f.toFinsupp g.toFinsupp)

lemma sfCoprod_one_add_sfGen {q : ℕ} (i : Fin q) :
    sfCoprod (1 + sfGen i) = (1 + sfInl (sfGen i)) * (1 + sfInr (sfGen i)) := by
  let _ : Ring (SFAlgRaw q) := instRingSFAlgRaw
  let _ : Ring (SFAlg2Raw q) := instRingSFAlg2Raw
  exact SFAlg2.ext (sfCoprodRaw_one_add_sfGenRaw i)

/-- Dynkin–Specht–Wever identity on the full-length permutation slice of any primitive element of
`SFAlg q`: `q • ∑ σ, u(σ) • ∏ x(σ k) = ∑ σ, u(σ) • [x(σ 0), […, x(σ (q-1))]]`. -/
theorem sf_dsw_primitive_full {n q : ℕ} (hq : 1 ≤ q) (u : SFAlg q)
    (hu : sfCoprod u = sfInl u + sfInr u) (x : Fin q → QubitOp n) :
    (q : ℚ) • ∑ σ : Equiv.Perm (Fin q), sfCoeff u (permWord σ) • (List.ofFn fun k => x (σ k)).prod =
      ∑ σ : Equiv.Perm (Fin q), sfCoeff u (permWord σ) • rightIterComm q (fun k => x (σ k)) := by
  let _ : Ring (SFAlgRaw q) := instRingSFAlgRaw
  let _ : Ring (SFAlg2Raw q) := instRingSFAlg2Raw
  exact sf_dsw_primitive_full_raw hq u.toFinsupp (congrArg SFAlg2.toFinsupp hu) x

end PublicInterface

end Papers.arxiv_2404_02966
