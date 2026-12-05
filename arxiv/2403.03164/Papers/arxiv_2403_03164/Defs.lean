module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Valette, Guillaume Valette, "A remark
   on $\mathscr{C}^\infty$ definable equivalence", arXiv:2403.03164,
   https://arxiv.org/abs/2403.03164, DOI: https://doi.org/10.4064/ap230321-10-8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.EuclideanFamily
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PositiveMinorant
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Diffeomorphism

/-!
# Definable Deformations and $(\varepsilon, \mathscr{C}^p)$ Triviality

Formalizes the paper definitions of definable deformations $(Z_t)_{t \in [0, 1]}$ of an embedded
submanifold $M \subseteq \mathbb{R}^n$, $(\varepsilon, \mathscr{C}^p)$ trivializations, and
definable $(\varepsilon, \mathscr{C}^p)$ triviality over `Real.OMinimalStructure` on canonical
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `Papers.arxiv_2403_03164.IsDefinableDeformation`: a `D`-definable family `(Z t)_{t ∈ [0, 1]}`
  of `C^p` embedded submanifolds of `ℝ^n` with `Z 0 = M`.
- `Papers.arxiv_2403_03164.IsTrivializingFamily`: explicit witness predicate for a jointly `C^p`
  family of `C^p` submanifold diffeomorphisms `φ t : M → Z t` (`t ∈ [0, 1]`) with `φ 0 = id` on
  `M` satisfying `‖x - φ t x‖ < ε x` and `‖u - submanifoldFDeriv M (φ t) x u‖ < ε x` for unit
  `u ∈ T_x M`.
- `Papers.arxiv_2403_03164.IsEpsCpTrivial`: $(\varepsilon, \mathscr{C}^p)$ triviality.
- `Papers.arxiv_2403_03164.IsDefinablyEpsCpTrivial`: definable $(\varepsilon, \mathscr{C}^p)$
  triviality.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.03164`):

- Section 2, Definition (`\label{eq_istopie_approx}`, lines 225–231):
  `IsDefinableDeformation`, `IsTrivializingFamily`, `IsEpsCpTrivial`, `IsDefinablyEpsCpTrivial`.

## Formalization Notes

None.
-/

public section

open Set
open scoped ContDiff Manifold

namespace Papers.arxiv_2403_03164

/-! ### Definable Deformations -/

/-- A family `(Z t)_{t ∈ [0, 1]}` of subsets of `EuclideanSpace ℝ (Fin n)` is a `D`-definable `C^p`
deformation of `M` if it is a `D`-definable real-parameterized family over `[0, 1]`, satisfies
`Z 0 = M`, and each fiber `Z t` (`t ∈ [0, 1]`) is a `C^p` embedded submanifold of `ℝ^n`. -/
def IsDefinableDeformation (D : Real.OMinimalStructure) {n : ℕ} (p : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  D.IsDefinableRealFamily (Set.Icc (0 : ℝ) 1) Z ∧
    Z 0 = M ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d : ℕ,
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p d (Z t)

/-- Definitional equation for `IsDefinableDeformation`. -/
lemma isDefinableDeformation_def (D : Real.OMinimalStructure) {n : ℕ} (p : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n))) :
    IsDefinableDeformation D p M Z =
      (D.IsDefinableRealFamily (Set.Icc (0 : ℝ) 1) Z ∧
        Z 0 = M ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d : ℕ,
          Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p d (Z t)) := by
  rfl

/-- Unfolding characterization of `IsDefinableDeformation`. -/
@[simp, grind =]
lemma isDefinableDeformation_iff {D : Real.OMinimalStructure} {n : ℕ} {p : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))} :
    IsDefinableDeformation D p M Z ↔
      D.IsDefinableRealFamily (Set.Icc (0 : ℝ) 1) Z ∧
        Z 0 = M ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d : ℕ,
          Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p d (Z t) :=
  Iff.rfl

namespace IsDefinableDeformation

variable {D : Real.OMinimalStructure} {n : ℕ} {p q : ℕ∞ω}
  {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}

/-- Underlying definable real-parameterized family over `[0, 1]`. -/
theorem definable_family (hZ : IsDefinableDeformation D p M Z) :
    D.IsDefinableRealFamily (Set.Icc (0 : ℝ) 1) Z :=
  hZ.1

/-- Initial fiber identity `Z 0 = M`. -/
theorem zero_eq (hZ : IsDefinableDeformation D p M Z) : Z 0 = M :=
  hZ.2.1

/-- Symmetric initial fiber identity `M = Z 0`. -/
theorem zero_eq_symm (hZ : IsDefinableDeformation D p M Z) : M = Z 0 :=
  hZ.2.1.symm

/-- Each fiber `Z t` (`t ∈ [0, 1]`) is `D`-definable Euclidean. -/
theorem fiber_definable (hZ : IsDefinableDeformation D p M Z) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : D.IsDefinableEuclidean (Z t) :=
  hZ.1.fiber t ht

/-- Each fiber `Z t` (`t ∈ [0, 1]`) is a `C^p` embedded submanifold of `ℝ^n`. -/
theorem isEmbeddedSubmanifold (hZ : IsDefinableDeformation D p M Z) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d : ℕ, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p d (Z t) :=
  hZ.2.2 t ht

/-- Lowering the submanifold regularity of a definable deformation. -/
theorem mono_regularity (hZ : IsDefinableDeformation D p M Z) (hqp : q ≤ p) :
    IsDefinableDeformation D q M Z :=
  ⟨hZ.1, hZ.2.1, fun t ht ↦ let ⟨d, hd⟩ := hZ.2.2 t ht
    ⟨d, Manifold.isEmbeddedSubmanifold_mono_regularity hqp hd⟩⟩

/-- Constant family `t ↦ M` is a `D`-definable `C^p` deformation of any `D`-definable `C^p`
embedded submanifold `M`. -/
theorem const {d : ℕ} (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p d M) :
    IsDefinableDeformation D p M (fun _ ↦ M) := by
  have hIcc : D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ Set.Icc (0 : ℝ) 1} :=
    (Real.OMinimalStructure.IsDefinable.const_le_coord D 0 (0 : Fin 1)).inter
      (Real.OMinimalStructure.IsDefinable.coord_le_const D (0 : Fin 1) 1)
  exact ⟨Real.OMinimalStructure.IsDefinableRealFamily.const hIcc hM_def, rfl,
    fun _ _ ↦ ⟨d, hM⟩⟩

end IsDefinableDeformation

/-! ### `(ε, C^p)` Trivializations and Definable Triviality -/

/-- A family `φ t : M → Z t` (`t ∈ [0, 1]`) is an `(ε, C^p)` trivializing family for `(M, Z)` if
`(t, x) ↦ φ t x` is `C^p` on `[0, 1] ×ˢ M`, each `φ t` is a `C^p` submanifold diffeomorphism
`M → Z t`, `φ 0` is the identity on `M`, and `‖x - φ t x‖ < ε x` as well as
`‖u - d_x(φ t)(u)‖ < ε x` for all `x ∈ M` and unit vectors `u ∈ T_x M`. -/
def IsTrivializingFamily {n : ℕ} (p : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (ε : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ p (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ M) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Manifold.IsSubmanifoldDiffeomorphOn p M (Z t) (φ t)) ∧
    (∀ x ∈ M, φ 0 x = x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, ‖x - φ t x‖ < ε x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M,
      ∀ u : Manifold.euclideanTangentSubspace M x,
        ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 →
          ‖(u : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv M (φ t) x u‖ < ε x)

/-- Definitional equation for `IsTrivializingFamily`. -/
lemma isTrivializingFamily_def {n : ℕ} (p : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (ε : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsTrivializingFamily p M Z ε φ =
      (ContDiffOn ℝ p (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ q.1 q.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ M) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Manifold.IsSubmanifoldDiffeomorphOn p M (Z t) (φ t)) ∧
        (∀ x ∈ M, φ 0 x = x) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, ‖x - φ t x‖ < ε x) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M,
          ∀ u : Manifold.euclideanTangentSubspace M x,
            ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 →
              ‖(u : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv M (φ t) x u‖ <
                ε x)) := by
  rfl

/-- Unfolding characterization of `IsTrivializingFamily`. -/
@[simp, grind =]
lemma isTrivializingFamily_iff {n : ℕ} {p : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {ε : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsTrivializingFamily p M Z ε φ ↔
      ContDiffOn ℝ p (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ q.1 q.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ M) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Manifold.IsSubmanifoldDiffeomorphOn p M (Z t) (φ t)) ∧
        (∀ x ∈ M, φ 0 x = x) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, ‖x - φ t x‖ < ε x) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M,
          ∀ u : Manifold.euclideanTangentSubspace M x,
            ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 →
              ‖(u : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv M (φ t) x u‖ <
                ε x) :=
  Iff.rfl

namespace IsTrivializingFamily

variable {n : ℕ} {p q : ℕ∞ω}
  {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
  {ε ε' : EuclideanSpace ℝ (Fin n) → ℝ}
  {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Joint `C^p` regularity on `[0, 1] ×ˢ M` of a trivializing family. -/
theorem contDiffOn (hφ : IsTrivializingFamily p M Z ε φ) :
    ContDiffOn ℝ p (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ M) :=
  hφ.1

/-- Each slice `φ t` (`t ∈ [0, 1]`) is a `C^p` submanifold diffeomorphism `M → Z t`. -/
theorem diffeomorphOn (hφ : IsTrivializingFamily p M Z ε φ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Manifold.IsSubmanifoldDiffeomorphOn p M (Z t) (φ t) :=
  hφ.2.1 t ht

/-- Initial condition `φ 0 x = x` on `M`. -/
theorem zero_apply (hφ : IsTrivializingFamily p M Z ε φ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ M) : φ 0 x = x :=
  hφ.2.2.1 x hx

/-- Pointwise displacement bound `‖x - φ t x‖ < ε x` for `t ∈ [0, 1]` and `x ∈ M`. -/
theorem norm_sub_lt (hφ : IsTrivializingFamily p M Z ε φ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M) :
    ‖x - φ t x‖ < ε x :=
  hφ.2.2.2.1 t ht x hx

/-- Tangent-differential bound `‖u - d_x(φ t)(u)‖ < ε x` for unit `u ∈ T_x M`. -/
theorem norm_sub_submanifoldFDeriv_lt (hφ : IsTrivializingFamily p M Z ε φ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M)
    {u : Manifold.euclideanTangentSubspace M x} (hu1 : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1) :
    ‖(u : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv M (φ t) x u‖ < ε x :=
  hφ.2.2.2.2 t ht x hx u hu1

/-- Monotonicity of `IsTrivializingFamily` under pointwise larger tolerance functions `ε ≤ ε'`. -/
theorem mono_eps (hφ : IsTrivializingFamily p M Z ε φ) (hε : ∀ x ∈ M, ε x ≤ ε' x) :
    IsTrivializingFamily p M Z ε' φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.1, fun t ht x hx ↦ (hφ.2.2.2.1 t ht x hx).trans_le (hε x hx),
    fun t ht x hx u hu1 ↦ (hφ.2.2.2.2 t ht x hx u hu1).trans_le (hε x hx)⟩

/-- Lowering the regularity index `q ≤ p` preserves `IsTrivializingFamily`. -/
theorem mono_regularity (hφ : IsTrivializingFamily p M Z ε φ) (hqp : q ≤ p) :
    IsTrivializingFamily q M Z ε φ :=
  ⟨hφ.1.of_le hqp, fun t ht ↦ (hφ.2.1 t ht).mono_regularity hqp,
    hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2⟩

/-- The constant identity family `φ t x = x` trivializes the constant deformation `t ↦ M` for
any positive function `ε` on `M`. -/
theorem id_const (hε : ∀ x ∈ M, 0 < ε x) :
    IsTrivializingFamily p M (fun _ ↦ M) ε (fun _ x ↦ x) := by
  refine ⟨contDiff_snd.contDiffOn, fun _ _ ↦ Manifold.IsSubmanifoldDiffeomorphOn.refl p M,
    fun _ _ ↦ rfl, fun _ _ x hx ↦ ?_, fun _ _ x hx u _ ↦ ?_⟩
  · simpa only [sub_self, norm_zero] using hε x hx
  · rw [Manifold.submanifoldFDeriv_id_apply, sub_self, norm_zero]
    exact hε x hx

end IsTrivializingFamily

/-- A deformation `Z` of `M` is *(ε, C^p) trivial* if it admits an `(ε, C^p)` trivializing family
`φ t : M → Z t` (`t ∈ [0, 1]`). -/
def IsEpsCpTrivial {n : ℕ} (p : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (ε : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    IsTrivializingFamily p M Z ε φ

/-- Definitional equation for `IsEpsCpTrivial`. -/
lemma isEpsCpTrivial_def {n : ℕ} (p : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (ε : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEpsCpTrivial p M Z ε =
      (∃ φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsTrivializingFamily p M Z ε φ) := by
  rfl

/-- Unfolding characterization of `IsEpsCpTrivial`. -/
@[simp, grind =]
lemma isEpsCpTrivial_iff {n : ℕ} {p : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {ε : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsEpsCpTrivial p M Z ε ↔
      ∃ φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsTrivializingFamily p M Z ε φ :=
  Iff.rfl

/-- Monotonicity of `IsEpsCpTrivial` with respect to `ε ≤ ε'`. -/
theorem IsEpsCpTrivial.mono_eps {n : ℕ} {p : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {ε ε' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hZ : IsEpsCpTrivial p M Z ε) (hε : ∀ x ∈ M, ε x ≤ ε' x) :
    IsEpsCpTrivial p M Z ε' :=
  let ⟨φ, hφ⟩ := hZ
  ⟨φ, hφ.mono_eps hε⟩

/-- Lowering the regularity index `q ≤ p` preserves `IsEpsCpTrivial`. -/
theorem IsEpsCpTrivial.mono_regularity {n : ℕ} {p q : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {ε : EuclideanSpace ℝ (Fin n) → ℝ}
    (hZ : IsEpsCpTrivial p M Z ε) (hqp : q ≤ p) :
    IsEpsCpTrivial q M Z ε :=
  let ⟨φ, hφ⟩ := hZ
  ⟨φ, hφ.mono_regularity hqp⟩

/-- A deformation `Z` of `M` is *definably (ε, C^p) trivial* in `D` if it admits a `D`-definable
`(ε, C^p)` trivializing family `φ t : M → Z t` (`t ∈ [0, 1]`). -/
def IsDefinablyEpsCpTrivial (D : Real.OMinimalStructure) {n : ℕ} (p : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (ε : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    D.IsDefinableRealMapFamily (Set.Icc (0 : ℝ) 1) (fun _ ↦ M) φ ∧
      IsTrivializingFamily p M Z ε φ

/-- Definitional equation for `IsDefinablyEpsCpTrivial`. -/
lemma isDefinablyEpsCpTrivial_def (D : Real.OMinimalStructure) {n : ℕ} (p : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (ε : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDefinablyEpsCpTrivial D p M Z ε =
      (∃ φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        D.IsDefinableRealMapFamily (Set.Icc (0 : ℝ) 1) (fun _ ↦ M) φ ∧
          IsTrivializingFamily p M Z ε φ) := by
  rfl

/-- Unfolding characterization of `IsDefinablyEpsCpTrivial`. -/
@[simp, grind =]
lemma isDefinablyEpsCpTrivial_iff {D : Real.OMinimalStructure} {n : ℕ} {p : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {ε : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsDefinablyEpsCpTrivial D p M Z ε ↔
      ∃ φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        D.IsDefinableRealMapFamily (Set.Icc (0 : ℝ) 1) (fun _ ↦ M) φ ∧
          IsTrivializingFamily p M Z ε φ :=
  Iff.rfl

/-- Definable `(ε, C^p)` triviality implies `(ε, C^p)` triviality. -/
theorem IsDefinablyEpsCpTrivial.isEpsCpTrivial {D : Real.OMinimalStructure} {n : ℕ} {p : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {ε : EuclideanSpace ℝ (Fin n) → ℝ} (hZ : IsDefinablyEpsCpTrivial D p M Z ε) :
    IsEpsCpTrivial p M Z ε :=
  let ⟨φ, _, hφ⟩ := hZ
  ⟨φ, hφ⟩

/-- Monotonicity of `IsDefinablyEpsCpTrivial` with respect to `ε ≤ ε'`. -/
theorem IsDefinablyEpsCpTrivial.mono_eps {D : Real.OMinimalStructure} {n : ℕ} {p : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {ε ε' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hZ : IsDefinablyEpsCpTrivial D p M Z ε) (hε : ∀ x ∈ M, ε x ≤ ε' x) :
    IsDefinablyEpsCpTrivial D p M Z ε' :=
  let ⟨φ, hφ_def, hφ⟩ := hZ
  ⟨φ, hφ_def, hφ.mono_eps hε⟩

/-- Lowering the regularity index `q ≤ p` preserves `IsDefinablyEpsCpTrivial`. -/
theorem IsDefinablyEpsCpTrivial.mono_regularity {D : Real.OMinimalStructure} {n : ℕ} {p q : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {ε : EuclideanSpace ℝ (Fin n) → ℝ}
    (hZ : IsDefinablyEpsCpTrivial D p M Z ε) (hqp : q ≤ p) :
    IsDefinablyEpsCpTrivial D q M Z ε :=
  let ⟨φ, hφ_def, hφ⟩ := hZ
  ⟨φ, hφ_def, hφ.mono_regularity hqp⟩

/-- The constant deformation `t ↦ M` is definably `(ε, C^p)` trivial for every `ε ∈ 𝒟⁺(M)`. -/
theorem isDefinablyEpsCpTrivial_const {D : Real.OMinimalStructure} {n : ℕ} (p : ℕ∞ω)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_def : D.IsDefinableEuclidean M)
    {ε : EuclideanSpace ℝ (Fin n) → ℝ} (hε : ∀ x ∈ M, 0 < ε x) :
    IsDefinablyEpsCpTrivial D p M (fun _ ↦ M) ε := by
  have hIcc : D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ Set.Icc (0 : ℝ) 1} :=
    (Real.OMinimalStructure.IsDefinable.const_le_coord D 0 (0 : Fin 1)).inter
      (Real.OMinimalStructure.IsDefinable.coord_le_const D (0 : Fin 1) 1)
  exact ⟨fun _ x ↦ x,
    Real.OMinimalStructure.IsDefinableRealMapFamily.id
      (Real.OMinimalStructure.IsDefinableRealFamily.const hIcc hM_def),
    IsTrivializingFamily.id_const hε⟩

end Papers.arxiv_2403_03164
