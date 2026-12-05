module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiping Liu, Chengkai Zhu, Hua-Lei Yin, Xin
   Wang, "Quantum Coherence and Distinguishability as Complementary Resources: A
   Resource-Theoretic Perspective from Wave-Particle Duality", arXiv:2404.14323 (v1),
   https://arxiv.org/abs/2404.14323, DOI: https://doi.org/10.1103/PhysRevA.111.062215. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14323.Coherence

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hierarchy of Coherence-Free Operations and Deterministic State Preparation

Formalization of closure properties, the remaining strict operational separations in the coherence
hierarchy $\mathrm{SIO} \subsetneq \mathrm{IO} \subsetneq \mathrm{MIO}$ and
$\mathrm{SIO} \subsetneq \mathrm{DIO} \subsetneq \mathrm{MIO}$, and deterministic preparation of
arbitrary density matrices from the maximally coherent state $\Psi_d$ under strictly incoherent
operations:

1. **Kraus monomiality and closure of free operations**: row/column support characterizations of
   incoherent and strictly incoherent Kraus operators, closure of `IsSIO`, `IsIO`, `IsDIO`, and
   `IsMIO` under composition and post-composition with `dephasingChannel`, free-operation proofs
   for `dephasingChannel`, `partialTraceRight`, and basis-ancilla appending `appendBasisChannel`.
2. **Strict separation $\mathrm{DIO} \not\subseteq \mathrm{IO}$ on `Fin 3`**: an explicit rational
   three-Kraus qutrit channel in $\mathrm{DIO} \setminus \mathrm{IO}$, completing
   $\mathrm{SIO} \subsetneq \mathrm{DIO}$ and $\mathrm{IO} \subsetneq \mathrm{MIO}$.
3. **Deterministic state preparation from $\Psi_d$**: every density matrix $\rho \in \mathcal{D}$
   on a $d$-level system is prepared deterministically from `maxCoherentState n` by an `IsSIO`
   channel (and hence by `IsIO`, `IsDIO`, and `IsMIO` channels).

## Main declarations

- `Papers.arxiv_2404_14323.isSIO_dephasingChannel`,
  `Papers.arxiv_2404_14323.isIO_dephasingChannel`
- `Papers.arxiv_2404_14323.isSIO_partialTraceRight`,
  `Papers.arxiv_2404_14323.isIO_partialTraceRight`
- `Papers.arxiv_2404_14323.IsSIO.dephasingChannel_comp`,
  `Papers.arxiv_2404_14323.IsIO.dephasingChannel_comp`,
  `Papers.arxiv_2404_14323.IsDIO.dephasingChannel_comp`,
  `Papers.arxiv_2404_14323.IsMIO.dephasingChannel_comp`
- `Papers.arxiv_2404_14323.exists_isDIO_not_isIO`,
  `Papers.arxiv_2404_14323.exists_isDIO_not_isSIO`,
  `Papers.arxiv_2404_14323.exists_isMIO_not_isIO`
- `Papers.arxiv_2404_14323.exists_isSIO_map_maxCoherentState_eq`,
  `Papers.arxiv_2404_14323.exists_isIO_map_maxCoherentState_eq`,
  `Papers.arxiv_2404_14323.exists_isMIO_map_maxCoherentState_eq`

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v1`), Section II (lines 442–443) and
  Appendix B (`\label{appendix: QRT_coherence}`, lines 618–628).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Kraus support characterizations and free-operation closure -/

section Closure

/-- Entrywise formula for $M |i\rangle\langle i| M^\dagger$. -/
theorem mul_stdBasis_mul_conjTranspose_apply {n m : Type*} [Fintype n] [DecidableEq n]
    (M : CStarMatrix m n ℂ) (i : n) (a b : m) :
    (M * CStarMatrix.stdBasis i i * M.conjTranspose) a b = M a i * star (M b i) := by
  have hL (k : n) : (M * CStarMatrix.stdBasis i i) a k = if k = i then M a i else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
    · by_cases hki : k = i
      · subst hki; simp
      · simp [hki, Ne.symm hki]
    · intro r _ hri; simp [Ne.symm hri]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [CStarMatrix.mul_apply]
  simp_rw [hL, CStarMatrix.conjTranspose_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Entrywise formula for $M^\dagger |j\rangle\langle j| M$. -/
theorem conjTranspose_mul_stdBasis_mul_apply {n m : Type*} [Fintype m] [DecidableEq m]
    (M : CStarMatrix m n ℂ) (j : m) (a b : n) :
    (M.conjTranspose * CStarMatrix.stdBasis j j * M) a b = star (M j a) * M j b := by
  have hassoc : M.conjTranspose * CStarMatrix.stdBasis j j * M =
      M.conjTranspose * CStarMatrix.stdBasis j j * (M.conjTranspose).conjTranspose := by
    rw [CStarMatrix.conjTranspose_conjTranspose]
  rw [hassoc, mul_stdBasis_mul_conjTranspose_apply]
  simp [CStarMatrix.conjTranspose_apply]

/-- A matrix $M$ maps $|i\rangle\langle i|$ into the diagonal subalgebra iff column `i` of $M$ has
at most one nonzero entry. -/
theorem dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (M : CStarMatrix m n ℂ) (i : n) :
    dephasingChannel m (M * CStarMatrix.stdBasis i i * M.conjTranspose) =
      M * CStarMatrix.stdBasis i i * M.conjTranspose ↔
    ∀ a b : m, a ≠ b → M a i = 0 ∨ M b i = 0 := by
  refine ⟨fun h a b hab ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun X : CStarMatrix m m ℂ ↦ X a b) h
    simp only [dephasingChannel_apply, hab, ↓reduceIte, mul_stdBasis_mul_conjTranspose_apply] at h'
    exact (mul_eq_zero.mp h'.symm).imp id star_eq_zero.mp
  · ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp only [dephasingChannel_apply, hab, ↓reduceIte, mul_stdBasis_mul_conjTranspose_apply]
      rcases h a b hab with ha | hb <;> [simp [ha]; simp [hb]]

/-- A matrix $M$ satisfies $\Delta(M^\dagger |j\rangle\langle j| M) =
M^\dagger |j\rangle\langle j| M$ iff row `j` of $M$ has at most one nonzero entry. -/
theorem dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (M : CStarMatrix m n ℂ) (j : m) :
    dephasingChannel n (M.conjTranspose * CStarMatrix.stdBasis j j * M) =
      M.conjTranspose * CStarMatrix.stdBasis j j * M ↔
    ∀ a b : n, a ≠ b → M j a = 0 ∨ M j b = 0 := by
  refine ⟨fun h a b hab ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun X : CStarMatrix n n ℂ ↦ X a b) h
    simp only [dephasingChannel_apply, hab, ↓reduceIte, conjTranspose_mul_stdBasis_mul_apply] at h'
    exact (mul_eq_zero.mp h'.symm).imp star_eq_zero.mp id
  · ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp only [dephasingChannel_apply, hab, ↓reduceIte, conjTranspose_mul_stdBasis_mul_apply]
      rcases h a b hab with ha | hb <;> [simp [ha]; simp [hb]]

private lemma col_monomial_mul {n k m : Type*} [Fintype k]
    {A : CStarMatrix m k ℂ} {B : CStarMatrix k n ℂ}
    (hA : ∀ c : k, ∀ a b : m, a ≠ b → A a c = 0 ∨ A b c = 0)
    (hB : ∀ i : n, ∀ c d : k, c ≠ d → B c i = 0 ∨ B d i = 0)
    (i : n) (a b : m) (hab : a ≠ b) :
    (A * B) a i = 0 ∨ (A * B) b i = 0 := by
  classical
  by_cases hcol : ∃ c : k, B c i ≠ 0
  · obtain ⟨c, hc⟩ := hcol
    have heval (x : m) : (A * B) x i = A x c * B c i := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single c]
      · intro d _ hdc; simp [(hB i d c hdc).resolve_right hc]
      · intro hc'; exact (hc' (Finset.mem_univ c)).elim
    rw [heval a, heval b]
    rcases hA c a b hab with ha | hb <;> [exact Or.inl (by simp [ha]); exact Or.inr (by simp [hb])]
  · push Not at hcol
    left; rw [CStarMatrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by simp [hcol c]

private lemma row_monomial_mul {n k m : Type*} [Fintype k]
    {A : CStarMatrix m k ℂ} {B : CStarMatrix k n ℂ}
    (hA : ∀ j : m, ∀ c d : k, c ≠ d → A j c = 0 ∨ A j d = 0)
    (hB : ∀ c : k, ∀ a b : n, a ≠ b → B c a = 0 ∨ B c b = 0)
    (j : m) (a b : n) (hab : a ≠ b) :
    (A * B) j a = 0 ∨ (A * B) j b = 0 := by
  classical
  by_cases hrow : ∃ c : k, A j c ≠ 0
  · obtain ⟨c, hc⟩ := hrow
    have heval (y : n) : (A * B) j y = A j c * B c y := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single c]
      · intro d _ hdc; simp [(hA j d c hdc).resolve_right hc]
      · intro hc'; exact (hc' (Finset.mem_univ c)).elim
    rw [heval a, heval b]
    rcases hB c a b hab with ha | hb <;> [exact Or.inl (by simp [ha]); exact Or.inr (by simp [hb])]
  · push Not at hrow
    left; rw [CStarMatrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by simp [hrow c]

private lemma comp_schrodingerKraus_fin {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]
    [DecidableEq n] {Ψ : QuantumChannel k m} {Φ : QuantumChannel n k}
    {r₁ r₂ : ℕ} {K₁ : Fin r₁ → CStarMatrix m k ℂ} {K₂ : Fin r₂ → CStarMatrix k n ℂ}
    (hK₁ : ∀ Y, Ψ Y = CStarMatrix.schrodingerKrausMap K₁ Y)
    (hK₂ : ∀ X, Φ X = CStarMatrix.schrodingerKrausMap K₂ X) :
    let e := finProdFinEquiv (m := r₁) (n := r₂)
    let K : Fin (r₁ * r₂) → CStarMatrix m n ℂ := fun s ↦ K₁ (e.symm s).1 * K₂ (e.symm s).2
    (∀ X, (Ψ.comp Φ) X = CStarMatrix.schrodingerKrausMap K X) ∧
      (∑ s : Fin (r₁ * r₂), (K s).conjTranspose * K s = 1) := by
  intro e K
  have hact (X : CStarMatrix n n ℂ) : (Ψ.comp Φ) X = CStarMatrix.schrodingerKrausMap K X := by
    rw [QuantumChannel.comp_apply, hK₁, hK₂, CStarMatrix.schrodingerKrausMap_apply,
      CStarMatrix.schrodingerKrausMap_apply, CStarMatrix.schrodingerKrausMap_apply,
      ← e.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    have hdist (Y : Fin r₂ → CStarMatrix k k ℂ) :
        K₁ s₁ * (∑ s₂, Y s₂) * (K₁ s₁).conjTranspose =
          ∑ s₂, K₁ s₁ * Y s₂ * (K₁ s₁).conjTranspose := by
      ext a b
      calc (K₁ s₁ * (∑ s₂, Y s₂) * (K₁ s₁).conjTranspose) a b
          = ∑ d, ∑ c, ∑ s₂, K₁ s₁ a c * Y s₂ c d * (K₁ s₁).conjTranspose d b := by
            simp only [CStarMatrix.mul_apply, CStarMatrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ d, ∑ s₂, ∑ c, K₁ s₁ a c * Y s₂ c d * (K₁ s₁).conjTranspose d b :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s₂, ∑ d, ∑ c, K₁ s₁ a c * Y s₂ c d * (K₁ s₁).conjTranspose d b := Finset.sum_comm
        _ = (∑ s₂, K₁ s₁ * Y s₂ * (K₁ s₁).conjTranspose) a b := by
            simp only [CStarMatrix.mul_apply, CStarMatrix.sum_apply, Finset.sum_mul]
    rw [hdist]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    have hev : K (e (s₁, s₂)) = K₁ s₁ * K₂ s₂ := by simp [K]
    rw [hev]
    apply CStarMatrix.ofMatrix.symm.injective
    change CStarMatrix.ofMatrix.symm (K₁ s₁) *
        (CStarMatrix.ofMatrix.symm (K₂ s₂) * CStarMatrix.ofMatrix.symm X *
          (CStarMatrix.ofMatrix.symm (K₂ s₂)).conjTranspose) *
        (CStarMatrix.ofMatrix.symm (K₁ s₁)).conjTranspose =
      CStarMatrix.ofMatrix.symm (K₁ s₁) * CStarMatrix.ofMatrix.symm (K₂ s₂) *
        CStarMatrix.ofMatrix.symm X *
        (CStarMatrix.ofMatrix.symm (K₁ s₁) * CStarMatrix.ofMatrix.symm (K₂ s₂)).conjTranspose
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine ⟨hact, (QuantumInformation.isTracePreserving_schrodingerKrausMap_iff K).mp fun X ↦ ?_⟩
  change CStarMatrix.trace (CStarMatrix.schrodingerKrausMap K X) = CStarMatrix.trace X
  rw [← hact X]
  exact (Ψ.comp Φ).trace_map X

/-- The identity channel is strictly incoherent. -/
theorem isSIO_id (n : Type*) [Fintype n] [DecidableEq n] :
    IsSIO (QuantumChannel.id n) := by
  have h1 : (1 : CStarMatrix n n ℂ).conjTranspose = 1 := star_one _
  refine ⟨1, fun _ ↦ 1, fun X ↦ ?_, by simp [h1], fun _ i ↦ ?_, fun _ j ↦ ?_⟩
  · simp [CStarMatrix.schrodingerKrausMap_apply, h1]
  · rw [dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff]
    intro a b hab
    by_cases hai : a = i
    · subst hai; exact Or.inr (by simp [Ne.symm hab])
    · exact Or.inl (by simp [hai])
  · rw [dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff]
    intro a b hab
    by_cases hja : j = a
    · subst hja; exact Or.inr (by simp [hab])
    · exact Or.inl (by simp [hja])

/-- The identity channel is an incoherent operation. -/
theorem isIO_id (n : Type*) [Fintype n] [DecidableEq n] :
    IsIO (QuantumChannel.id n) :=
  (isSIO_id n).isIO

/-- The identity channel is dephasing-covariant. -/
theorem isDIO_id (n : Type*) [Fintype n] [DecidableEq n] :
    IsDIO (QuantumChannel.id n) :=
  (isSIO_id n).isDIO

/-- Composition of DIO channels is DIO. -/
theorem IsDIO.comp {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]
    [DecidableEq n] [DecidableEq k] [DecidableEq m]
    {Ψ : QuantumChannel k m} {Φ : QuantumChannel n k} (hΨ : IsDIO Ψ) (hΦ : IsDIO Φ) :
    IsDIO (Ψ.comp Φ) := by
  refine QuantumChannel.ext fun X ↦ ?_
  simp only [QuantumChannel.comp_apply]
  rw [hΨ.dephasingChannel_apply, hΦ.dephasingChannel_apply]

/-- Composition of IO channels is IO. -/
theorem IsIO.comp {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]
    [DecidableEq n] [DecidableEq k] [DecidableEq m]
    {Ψ : QuantumChannel k m} {Φ : QuantumChannel n k} (hΨ : IsIO Ψ) (hΦ : IsIO Φ) :
    IsIO (Ψ.comp Φ) := by
  obtain ⟨r₁, K₁, hK₁, _, hinc₁⟩ := hΨ
  obtain ⟨r₂, K₂, hK₂, _, hinc₂⟩ := hΦ
  obtain ⟨hact, hsum⟩ := comp_schrodingerKraus_fin hK₁ hK₂
  let e := finProdFinEquiv (m := r₁) (n := r₂)
  refine ⟨r₁ * r₂, fun s ↦ K₁ (e.symm s).1 * K₂ (e.symm s).2, hact, hsum, fun s i ↦ ?_⟩
  rw [dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff]
  exact col_monomial_mul
    (fun c ↦ (dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff _ _).mp
      (hinc₁ (e.symm s).1 c))
    (fun j ↦ (dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff _ _).mp
      (hinc₂ (e.symm s).2 j)) i

/-- Composition of SIO channels is SIO. -/
theorem IsSIO.comp {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]
    [DecidableEq n] [DecidableEq k] [DecidableEq m]
    {Ψ : QuantumChannel k m} {Φ : QuantumChannel n k} (hΨ : IsSIO Ψ) (hΦ : IsSIO Φ) :
    IsSIO (Ψ.comp Φ) := by
  obtain ⟨r₁, K₁, hK₁, _, hinc₁, hadj₁⟩ := hΨ
  obtain ⟨r₂, K₂, hK₂, _, hinc₂, hadj₂⟩ := hΦ
  obtain ⟨hact, hsum⟩ := comp_schrodingerKraus_fin hK₁ hK₂
  let e := finProdFinEquiv (m := r₁) (n := r₂)
  refine ⟨r₁ * r₂, fun s ↦ K₁ (e.symm s).1 * K₂ (e.symm s).2, hact, hsum, fun s i ↦ ?_,
    fun s j ↦ ?_⟩
  · rw [dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff]
    exact col_monomial_mul
      (fun c ↦ (dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff _ _).mp
        (hinc₁ (e.symm s).1 c))
      (fun l ↦ (dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff _ _).mp
        (hinc₂ (e.symm s).2 l)) i
  · rw [dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff]
    exact row_monomial_mul
      (fun l ↦ (dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff _ _).mp
        (hadj₁ (e.symm s).1 l))
      (fun c ↦ (dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff _ _).mp
        (hadj₂ (e.symm s).2 c)) j

/-- The completely dephasing channel `dephasingChannel n` is strictly incoherent. -/
theorem isSIO_dephasingChannel (n : Type*) [Fintype n] [DecidableEq n] :
    IsSIO (dephasingChannel n) := by
  let e := Fintype.equivFin n
  let K : Fin (Fintype.card n) → CStarMatrix n n ℂ :=
    fun s ↦ CStarMatrix.stdBasis (e.symm s) (e.symm s)
  have hact (X : CStarMatrix n n ℂ) :
      dephasingChannel n X = CStarMatrix.schrodingerKrausMap K X := by
    change (∑ i : n, CStarMatrix.stdBasis i i * X * (CStarMatrix.stdBasis i i).conjTranspose) =
      ∑ s : Fin (Fintype.card n), K s * X * (K s).conjTranspose
    rw [← e.sum_comp]; simp [K]
  have hsum : ∑ s : Fin (Fintype.card n), (K s).conjTranspose * K s = 1 :=
    (QuantumInformation.isTracePreserving_schrodingerKrausMap_iff K).mp fun X ↦ by
      change CStarMatrix.trace (CStarMatrix.schrodingerKrausMap K X) = CStarMatrix.trace X
      rw [← hact X]; exact (dephasingChannel n).trace_map X
  refine ⟨Fintype.card n, K, hact, hsum, fun s i ↦ ?_, fun s j ↦ ?_⟩
  · rw [dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff]
    intro a b hab
    by_cases ha : e.symm s = a
    · exact Or.inr (by have hne : e.symm s ≠ b := ha ▸ hab; simp [K, hne])
    · exact Or.inl (by simp [K, ha])
  · rw [dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff]
    intro a b hab
    by_cases hj : e.symm s = j
    · by_cases ha : e.symm s = a
      · exact Or.inr (by have hne : e.symm s ≠ b := ha ▸ hab; simp [K, hne])
      · exact Or.inl (by simp [K, ha])
    · exact Or.inl (by simp [K, hj])

/-- The completely dephasing channel `dephasingChannel n` is an incoherent operation. -/
theorem isIO_dephasingChannel (n : Type*) [Fintype n] [DecidableEq n] :
    IsIO (dephasingChannel n) :=
  (isSIO_dephasingChannel n).isIO

/-- Post-composing an SIO channel with `dephasingChannel` preserves `IsSIO`. -/
theorem IsSIO.dephasingChannel_comp {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Φ : QuantumChannel n m} (hΦ : IsSIO Φ) :
    IsSIO ((dephasingChannel m).comp Φ) :=
  (isSIO_dephasingChannel m).comp hΦ

/-- Post-composing an IO channel with `dephasingChannel` preserves `IsIO`. -/
theorem IsIO.dephasingChannel_comp {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Φ : QuantumChannel n m} (hΦ : IsIO Φ) :
    IsIO ((dephasingChannel m).comp Φ) :=
  (isIO_dephasingChannel m).comp hΦ

/-- Post-composing a DIO channel with `dephasingChannel` preserves `IsDIO`. -/
theorem IsDIO.dephasingChannel_comp {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Φ : QuantumChannel n m} (hΦ : IsDIO Φ) :
    IsDIO ((dephasingChannel m).comp Φ) :=
  (isDIO_dephasingChannel m).comp hΦ

/-- Post-composing an MIO channel with `dephasingChannel` preserves `IsMIO`. -/
theorem IsMIO.dephasingChannel_comp {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Φ : QuantumChannel n m} (hΦ : IsMIO Φ) :
    IsMIO ((dephasingChannel m).comp Φ) :=
  (isMIO_dephasingChannel m).comp hΦ

/-- Partial trace over the right subsystem is strictly incoherent. -/
theorem isSIO_partialTraceRight (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsSIO (QuantumChannel.partialTraceRight m n) := by
  let e := Fintype.equivFin n
  let K : Fin (Fintype.card n) → CStarMatrix m (m × n) ℂ := fun s ↦
    CStarMatrix.ofMatrix (Matrix.of fun i (p : m × n) ↦ if p = (i, e.symm s) then 1 else 0)
  have hact (X : CStarMatrix (m × n) (m × n) ℂ) :
      QuantumChannel.partialTraceRight m n X = CStarMatrix.schrodingerKrausMap K X := by
    ext i j
    rw [QuantumChannel.partialTraceRight_apply, CStarMatrix.partialTraceRightCP_apply,
      CStarMatrix.schrodingerKrausMap_apply, CStarMatrix.sum_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hL (q : m × n) : (K (e t) * X) i q = X (i, t) q := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single (i, t)]
      · simp [K]
      · intro r _ hr; simp [K, hr]
      · intro hi; exact (hi (Finset.mem_univ (i, t))).elim
    rw [CStarMatrix.mul_apply]
    simp_rw [hL, CStarMatrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (j, t)]
    · simp [K]
    · intro q _ hq; simp [K, hq]
    · intro hj; exact (hj (Finset.mem_univ (j, t))).elim
  have hsum : ∑ s : Fin (Fintype.card n), (K s).conjTranspose * K s = 1 :=
    (QuantumInformation.isTracePreserving_schrodingerKrausMap_iff K).mp fun X ↦ by
      change CStarMatrix.trace (CStarMatrix.schrodingerKrausMap K X) = CStarMatrix.trace X
      rw [← hact X]; exact (QuantumChannel.partialTraceRight m n).trace_map X
  refine ⟨Fintype.card n, K, hact, hsum, fun s p ↦ ?_, fun s j ↦ ?_⟩
  · rw [dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff]
    intro a b hab
    by_cases ha : p = (a, e.symm s)
    · exact Or.inr (by have hne : p ≠ (b, e.symm s) := ha ▸ fun h ↦ hab (Prod.mk.inj h).1
                       simp [K, hne])
    · exact Or.inl (by simp [K, ha])
  · rw [dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff]
    intro p q hpq
    by_cases hp : p = (j, e.symm s)
    · subst hp; exact Or.inr (by simp [K, Ne.symm hpq])
    · exact Or.inl (by simp [K, hp])

/-- Partial trace over the right subsystem is an incoherent operation. -/
theorem isIO_partialTraceRight (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsIO (QuantumChannel.partialTraceRight m n) :=
  (isSIO_partialTraceRight m n).isIO

/-- Isometric quantum channel $X \mapsto X \otimes |i_0\rangle\langle i_0|$ appending a fixed
computational basis state on the right subsystem. -/
def appendBasisChannel (k n : Type*) [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (i₀ : n) : QuantumChannel k (k × n) :=
  QuantumChannel.ofSchrodingerKraus
    (fun _ : Fin 1 ↦ CStarMatrix.ofMatrix
      (Matrix.of fun (p : k × n) (c : k) ↦ if p = (c, i₀) then 1 else 0)) <| by
    rw [Fintype.sum_unique]
    ext a b
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single (a, i₀)]
    · by_cases hab : a = b <;> simp [CStarMatrix.conjTranspose_apply, CStarMatrix.one_apply, hab]
    · intro p _ hp; simp [CStarMatrix.conjTranspose_apply, hp]
    · intro hm; exact (hm (Finset.mem_univ (a, i₀))).elim

/-- Entrywise evaluation of `appendBasisChannel`. -/
@[simp] theorem appendBasisChannel_apply {k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (i₀ : n) (X : CStarMatrix k k ℂ) (p q : k × n) :
    appendBasisChannel k n i₀ X p q = if p.2 = i₀ ∧ q.2 = i₀ then X p.1 q.1 else 0 := by
  rw [appendBasisChannel, QuantumChannel.ofSchrodingerKraus_apply, CStarMatrix.sum_apply,
    Fintype.sum_unique]
  have hL (c : k) :
      (CStarMatrix.ofMatrix (Matrix.of fun (r : k × n) (d : k) ↦
        if r = (d, i₀) then (1 : ℂ) else 0) * X) p c =
      if p.2 = i₀ then X p.1 c else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single p.1]
    · rcases p with ⟨p₁, p₂⟩; by_cases hp : p₂ = i₀ <;> simp [hp]
    · intro d _ hd; simp [show p ≠ (d, i₀) from fun h ↦ hd (congrArg Prod.fst h).symm]
    · intro hm; exact (hm (Finset.mem_univ p.1)).elim
  rw [CStarMatrix.mul_apply]
  simp_rw [hL, CStarMatrix.conjTranspose_apply]
  rw [Finset.sum_eq_single q.1]
  · rcases q with ⟨q₁, q₂⟩; by_cases hp : p.2 = i₀ <;> by_cases hq : q₂ = i₀ <;> simp [hp, hq]
  · intro c _ hc; simp [show q ≠ (c, i₀) from fun h ↦ hc (congrArg Prod.fst h).symm]
  · intro hm; exact (hm (Finset.mem_univ q.1)).elim

/-- Tracing out the appended basis state recovers the identity channel. -/
@[simp] theorem partialTraceRight_comp_appendBasisChannel (k n : Type*) [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (i₀ : n) :
    (QuantumChannel.partialTraceRight k n).comp (appendBasisChannel k n i₀) =
      QuantumChannel.id k := by
  refine QuantumChannel.ext fun X ↦ ?_
  ext a b
  rw [QuantumChannel.comp_apply, QuantumChannel.partialTraceRight_apply,
    CStarMatrix.partialTraceRightCP_apply, Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact (hm (Finset.mem_univ i₀)).elim

/-- `appendBasisChannel k n i₀` is strictly incoherent. -/
theorem isSIO_appendBasisChannel (k n : Type*) [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (i₀ : n) :
    IsSIO (appendBasisChannel k n i₀) := by
  let K : Fin 1 → CStarMatrix (k × n) k ℂ := fun _ ↦
    CStarMatrix.ofMatrix (Matrix.of fun (p : k × n) (c : k) ↦ if p = (c, i₀) then 1 else 0)
  have hsum : ∑ s : Fin 1, (K s).conjTranspose * K s = 1 :=
    (QuantumInformation.isTracePreserving_schrodingerKrausMap_iff K).mp
      (appendBasisChannel k n i₀).isTracePreserving
  refine ⟨1, K, fun _ ↦ rfl, hsum, fun _ c ↦ ?_, fun _ p ↦ ?_⟩
  · rw [dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff]
    intro p q hpq
    by_cases hp : p = (c, i₀)
    · subst hp; exact Or.inr (by simp [K, Ne.symm hpq])
    · exact Or.inl (by simp [K, hp])
  · rw [dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff]
    intro a b hab
    by_cases ha : p = (a, i₀)
    · exact Or.inr (by have hne : p ≠ (b, i₀) := ha ▸ fun h ↦ hab (Prod.mk.inj h).1; simp [K, hne])
    · exact Or.inl (by simp [K, ha])

end Closure

/-! ### 2. Strict operational separation $\mathrm{DIO} \not\subseteq \mathrm{IO}$ on `Fin 3` -/

section StrictHierarchy

private def quadVal {m n : Type*} [Fintype m] [Fintype n]
    (M : CStarMatrix m n ℂ) (v : m → ℂ) (ψ : n → ℂ) : ℂ :=
  ∑ a : m, star (v a) * ∑ i : n, M a i * ψ i

private lemma sum_star_mul_kraus_pureState_re {m n : Type*} [Fintype m] [Fintype n]
    (M : CStarMatrix m n ℂ) (v : m → ℂ) (ψ : n → ℂ) :
    (∑ a : m, ∑ b : m,
      star (v a) * (M * CStarMatrix.pureState ψ * M.conjTranspose) a b * v b).re =
    Complex.normSq (quadVal M v ψ) := by
  have hentry (a b : m) :
      (M * CStarMatrix.pureState ψ * M.conjTranspose) a b =
        (∑ i : n, M a i * ψ i) * star (∑ j : n, M b j * ψ j) := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.pureState_apply,
      CStarMatrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstar : star (quadVal M v ψ) = ∑ b : m, star (∑ j : n, M b j * ψ j) * v b := by
    simp [quadVal, mul_comm]
  have hprod :
      (∑ a : m, ∑ b : m,
        star (v a) * (M * CStarMatrix.pureState ψ * M.conjTranspose) a b * v b) =
      quadVal M v ψ * star (quadVal M v ψ) := by
    simp_rw [hentry]; rw [hstar, quadVal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma sum_star_mul_sum_kraus_pureState_re {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] (K : ι → CStarMatrix m n ℂ) (v : m → ℂ) (ψ : n → ℂ) :
    (∑ a : m, ∑ b : m, star (v a) *
      (∑ s : ι, K s * CStarMatrix.pureState ψ * (K s).conjTranspose) a b * v b).re =
    ∑ s : ι, Complex.normSq (quadVal (K s) v ψ) := by
  simp_rw [CStarMatrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm, Complex.re_sum]
  exact Finset.sum_congr rfl fun s _ ↦ sum_star_mul_kraus_pureState_re (K s) v ψ

/-- Strict separation $\mathrm{DIO} \not\subseteq \mathrm{IO}$: there exists a qutrit quantum
channel on `Fin 3` that commutes with `dephasingChannel (Fin 3)` yet admits no incoherent Kraus
representation. -/
theorem exists_isDIO_not_isIO :
    ∃ Φ : QuantumChannel (Fin 3) (Fin 3), IsDIO Φ ∧ ¬ IsIO Φ := by
  let E (i j : Fin 3) : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.stdBasis i j
  let L : Fin 3 → CStarMatrix (Fin 3) (Fin 3) ℂ :=
    ![(1 / 3 : ℂ) • ((2 : ℂ) • E 0 1 + E 1 2 - (2 : ℂ) • E 2 0 + E 2 2),
      (1 / 3 : ℂ) • (E 0 0 + (2 : ℂ) • E 1 1 + E 1 2 + E 2 2),
      (1 / 3 : ℂ) • (E 1 1 - (2 : ℂ) • E 1 2 + (2 : ℂ) • E 2 0 + E 2 2)]
  have hsum : ∑ t : Fin 3, (L t).conjTranspose * L t = 1 := by
    rw [Fin.sum_univ_three]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, E, Fin.sum_univ_three, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
        Complex.conj_ofNat] <;> norm_num
  let Φ : QuantumChannel (Fin 3) (Fin 3) := QuantumChannel.ofSchrodingerKraus L hsum
  refine ⟨Φ, ?_, fun hio ↦ ?_⟩
  · refine QuantumChannel.ext fun X ↦ ?_
    ext a b
    change dephasingChannel (Fin 3) (∑ t : Fin 3, L t * X * (L t).conjTranspose) a b =
      (∑ t : Fin 3, L t * dephasingChannel (Fin 3) X * (L t).conjTranspose) a b
    rw [dephasingChannel_apply, CStarMatrix.sum_apply, CStarMatrix.sum_apply,
      Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      simp [L, E, Fin.sum_univ_three, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
        dephasingChannel_apply, Complex.conj_ofNat] <;> ring
  · obtain ⟨r, K, hK, hsumK, hinc⟩ := hio
    have hnull (v ψ : Fin 3 → ℂ) (hL : ∀ t : Fin 3, quadVal (L t) v ψ = 0) (s : Fin r) :
        quadVal (K s) v ψ = 0 := by
      have hquad : ∑ s' : Fin r, Complex.normSq (quadVal (K s') v ψ) =
          ∑ t : Fin 3, Complex.normSq (quadVal (L t) v ψ) := by
        rw [← sum_star_mul_sum_kraus_pureState_re K v ψ,
          ← sum_star_mul_sum_kraus_pureState_re L v ψ]
        have heq := hK (CStarMatrix.pureState ψ)
        rw [CStarMatrix.schrodingerKrausMap_apply] at heq
        rw [← heq]; rfl
      have hzero_sum : ∑ s' : Fin r, Complex.normSq (quadVal (K s') v ψ) = 0 := by
        rw [hquad, Fin.sum_univ_three, hL 0, hL 1, hL 2]; simp
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp
          hzero_sum s (Finset.mem_univ s))
    have hK_zero (s : Fin r) : K s = 0 := by
      have q1 := hnull ![1, 0, 0] ![0, 0, 1]
        (fun t ↦ by fin_cases t <;> simp [quadVal, Fin.sum_univ_three, L, E]) s
      have q2 := hnull ![0, 1, 0] ![1, 0, 0]
        (fun t ↦ by fin_cases t <;> simp [quadVal, Fin.sum_univ_three, L, E]) s
      have q3 := hnull ![0, 0, 1] ![0, 1, 0]
        (fun t ↦ by fin_cases t <;> simp [quadVal, Fin.sum_univ_three, L, E]) s
      have q4 := hnull ![0, 1, 1] ![-1, 1, -1]
        (fun t ↦ by fin_cases t <;> simp [quadVal, Fin.sum_univ_three, L, E] <;> ring) s
      have q5 := hnull ![2, 0, 1] ![-1, -1, 2] (fun t ↦ by
        fin_cases t <;> simp [quadVal, Fin.sum_univ_three, L, E, Complex.conj_ofNat] <;> ring) s
      have q6 := hnull ![-2, 2, 1] ![3, 0, 2] (fun t ↦ by
        fin_cases t <;> simp [quadVal, Fin.sum_univ_three, L, E, Complex.conj_ofNat] <;> ring) s
      simp only [quadVal, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Complex.star_def, map_zero, map_one, map_neg,
        Complex.conj_ofNat, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
        at q1 q2 q3 q4 q5 q6
      rw [q2, q3] at q4; rw [q1, q3] at q5; rw [q1, q2] at q6
      let α : ℂ := K s 0 1 / 2
      let β : ℂ := K s 0 0
      let γ : ℂ := K s 1 1 - 2 * K s 0 0
      have h01 : K s 0 1 = 2 * α := by dsimp [α]; ring
      have h00 : K s 0 0 = β := rfl
      have h11 : K s 1 1 = 2 * β + γ := by dsimp [β, γ]; ring
      have h22 : K s 2 2 = α + β + γ := by
        dsimp [α, β, γ]; linear_combination -q4 + (1 / 4 : ℂ) * q5 - (1 / 4 : ℂ) * q6
      have h20 : K s 2 0 = -2 * α + 2 * γ := by
        dsimp [α, β, γ]; linear_combination -2 * q4 - (1 / 2 : ℂ) * q5 - (1 / 2 : ℂ) * q6
      have h12 : K s 1 2 = α + β - 2 * γ := by
        dsimp [α, β, γ]; linear_combination 2 * q4 + (1 / 4 : ℂ) * q5 + (3 / 4 : ℂ) * q6
      have hc0 := (dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff (K s) 0).mp
        (hinc s 0) 0 2 (by decide)
      have hc1 := (dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff (K s) 1).mp
        (hinc s 1) 0 1 (by decide)
      have hc2 := (dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff (K s) 2).mp
        (hinc s 2) 1 2 (by decide)
      rw [h00, h20] at hc0; rw [h01, h11] at hc1; rw [h12, h22] at hc2
      have hαβγ : α = 0 ∧ β = 0 ∧ γ = 0 := by
        rcases hc0 with hβ | hαγ <;> rcases hc1 with hα | hγ <;> rcases hc2 with h1 | h2
        · exact ⟨by linear_combination (1 / 2 : ℂ) * hα, hβ,
            by linear_combination -(1 / 2 : ℂ) * h1 + (1 / 4 : ℂ) * hα + (1 / 2 : ℂ) * hβ⟩
        · exact ⟨by linear_combination (1 / 2 : ℂ) * hα, hβ,
            by linear_combination h2 - (1 / 2 : ℂ) * hα - hβ⟩
        · exact ⟨by linear_combination h1 - 5 * hβ + 2 * hγ, hβ, by linear_combination hγ - 2 * hβ⟩
        · exact ⟨by linear_combination h2 + hβ - hγ, hβ, by linear_combination hγ - 2 * hβ⟩
        · exact ⟨by linear_combination (1 / 2 : ℂ) * hα,
            by linear_combination h1 + (1 / 2 : ℂ) * hα + hαγ,
            by linear_combination (1 / 2 : ℂ) * hαγ + (1 / 2 : ℂ) * hα⟩
        · exact ⟨by linear_combination (1 / 2 : ℂ) * hα,
            by linear_combination h2 - hα - (1 / 2 : ℂ) * hαγ,
            by linear_combination (1 / 2 : ℂ) * hαγ + (1 / 2 : ℂ) * hα⟩
        · have hβ : β = 0 := by
            linear_combination (1 / 3 : ℂ) * h1 + (1 / 6 : ℂ) * hαγ + (1 / 3 : ℂ) * hγ
          have hγ' : γ = 0 := by linear_combination hγ - 2 * hβ
          exact ⟨by linear_combination -(1 / 2 : ℂ) * hαγ + hγ', hβ, hγ'⟩
        · have hβ : β = 0 := by
            linear_combination -(1 / 3 : ℂ) * h2 - (1 / 6 : ℂ) * hαγ + (2 / 3 : ℂ) * hγ
          have hγ' : γ = 0 := by linear_combination hγ - 2 * hβ
          exact ⟨by linear_combination -(1 / 2 : ℂ) * hαγ + hγ', hβ, hγ'⟩
      rcases hαβγ with ⟨hα0, hβ0, hγ0⟩
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [q1, q2, q3, h00, h01, h11, h12, h20, h22, hα0, hβ0, hγ0]
    have h00 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hsumK
    simp [hK_zero] at h00

/-- Strict separation $\mathrm{SIO} \subsetneq \mathrm{DIO}$ on `Fin 3`. -/
theorem exists_isDIO_not_isSIO :
    ∃ Φ : QuantumChannel (Fin 3) (Fin 3), IsDIO Φ ∧ ¬ IsSIO Φ := by
  obtain ⟨Φ, hdio, hnio⟩ := exists_isDIO_not_isIO
  exact ⟨Φ, hdio, fun hsio ↦ hnio hsio.isIO⟩

/-- Strict separation $\mathrm{IO} \subsetneq \mathrm{MIO}$ on `Fin 3`. -/
theorem exists_isMIO_not_isIO :
    ∃ Φ : QuantumChannel (Fin 3) (Fin 3), IsMIO Φ ∧ ¬ IsIO Φ := by
  obtain ⟨Φ, hdio, hnio⟩ := exists_isDIO_not_isIO
  exact ⟨Φ, hdio.isMIO, hnio⟩

end StrictHierarchy

/-! ### 3. Deterministic state preparation from `maxCoherentState` -/

section StatePreparation

/-- Every density matrix $\rho$ on a finite-dimensional system `n` can be deterministically
prepared from `maxCoherentState n` by a strictly incoherent operation. -/
theorem exists_isSIO_map_maxCoherentState_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ∃ Φ : QuantumChannel n n, IsSIO Φ ∧ Φ (maxCoherentState n) = ρ := by
  have := hρ.nonempty
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := n))
  have hd' : Fintype.card n = d + 1 := hd
  let e : n ≃ Fin (d + 1) := (Fintype.equivFin n).trans (finCongr hd')
  let B : Matrix n n ℂ := CStarMatrix.ofMatrix.symm ρ
  have hpsd : B.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg
  have hB : B.IsHermitian := hpsd.isHermitian
  let U : Matrix n n ℂ := hB.eigenvectorUnitary
  let lam : n → ℝ := hB.eigenvalues
  have hU_unit (k : n) : ∑ a : n, star (U a k) * U a k = 1 := by
    have hUU := congrArg (fun M : Matrix n n ℂ ↦ M k k)
      (Unitary.coe_star_mul_self hB.eigenvectorUnitary)
    simpa [U, Matrix.mul_apply] using hUU
  have hlam_sum : ∑ k : n, (lam k : ℂ) = 1 := by
    simpa [B, lam, pow_one, ← CStarMatrix.trace_def, hρ.trace_eq_one] using
      (hB.trace_pow_eq_sum_eigenvalues_pow 1).symm
  let eqv := finProdFinEquiv (m := d + 1) (n := d + 1)
  let π (m : Fin (d + 1)) : n ≃ n := e.trans ((Equiv.addRight m).trans e.symm)
  let K : Fin ((d + 1) * (d + 1)) → CStarMatrix n n ℂ := fun s ↦
    let k := e.symm (eqv.symm s).1
    CStarMatrix.ofMatrix (Matrix.of fun a i ↦
      if a = π (eqv.symm s).2 i then (Real.sqrt (lam k) : ℂ) * U a k else 0)
  have hsq (k : n) : ((Real.sqrt (lam k) : ℂ) * star (Real.sqrt (lam k) : ℂ)) = (lam k : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hpsd.eigenvalues_nonneg k)]
  have hsum : ∑ s : Fin ((d + 1) * (d + 1)), (K s).conjTranspose * K s = 1 := by
    ext i j
    rw [CStarMatrix.sum_apply, ← eqv.sum_comp]; simp only [Fintype.sum_prod_type]
    have hterm (p m : Fin (d + 1)) :
        ((K (eqv (p, m))).conjTranspose * K (eqv (p, m))) i j =
          if i = j then
            (lam (e.symm p) : ℂ) * (star (U (π m i) (e.symm p)) * U (π m i) (e.symm p))
          else 0 := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single (π m i)]
      · by_cases hij : i = j
        · subst hij
          simp only [K, eqv.symm_apply_apply, CStarMatrix.conjTranspose_apply,
            CStarMatrix.ofMatrix_apply, Matrix.of_apply, ↓reduceIte, star_mul]
          linear_combination (star (U (π m i) (e.symm p)) * U (π m i) (e.symm p)) * hsq (e.symm p)
        · simp [K, eqv.symm_apply_apply, CStarMatrix.conjTranspose_apply, hij,
            show π m i ≠ π m j from fun h ↦ hij ((π m).injective h)]
      · intro a _ ha; simp [K, eqv.symm_apply_apply, CStarMatrix.conjTranspose_apply, ha]
      · intro hm; exact (hm (Finset.mem_univ (π m i))).elim
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, CStarMatrix.one_apply]
      have hshift (p : Fin (d + 1)) :
          (∑ m : Fin (d + 1), star (U (π m i) (e.symm p)) * U (π m i) (e.symm p)) = 1 :=
        (((Equiv.addLeft (e i)).trans e.symm).sum_comp
          fun a ↦ star (U a (e.symm p)) * U a (e.symm p)).trans (hU_unit (e.symm p))
      simp_rw [← Finset.mul_sum, hshift, mul_one]
      exact (e.symm.sum_comp fun k ↦ (lam k : ℂ)).trans hlam_sum
    · simp [hij]
  let Φ : QuantumChannel n n := QuantumChannel.ofSchrodingerKraus K hsum
  refine ⟨Φ, ⟨(d + 1) * (d + 1), K, fun _ ↦ rfl, hsum, fun s i ↦ ?_, fun s j ↦ ?_⟩, ?_⟩
  · rw [dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff]
    intro a b hab
    by_cases ha : a = π (eqv.symm s).2 i
    · subst ha; exact Or.inr (by simp [K, Ne.symm hab])
    · exact Or.inl (by simp [K, ha])
  · rw [dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff]
    intro a b hab
    by_cases ha : j = π (eqv.symm s).2 a
    · exact Or.inr (by simp [K, show j ≠ π (eqv.symm s).2 b from
        ha ▸ fun h ↦ hab ((π (eqv.symm s).2).injective h)])
    · exact Or.inl (by simp [K, ha])
  · ext a b
    change (∑ s : Fin ((d + 1) * (d + 1)),
      K s * maxCoherentState n * (K s).conjTranspose) a b = ρ a b
    rw [CStarMatrix.sum_apply, ← eqv.sum_comp]; simp only [Fintype.sum_prod_type]
    have hterm (p m : Fin (d + 1)) :
        (K (eqv (p, m)) * maxCoherentState n * (K (eqv (p, m))).conjTranspose) a b =
          ((Fintype.card n : ℝ) : ℂ)⁻¹ *
            ((lam (e.symm p) : ℂ) * U a (e.symm p) * star (U b (e.symm p))) := by
      have hL (q : n) : (K (eqv (p, m)) * maxCoherentState n) a q =
          (Real.sqrt (lam (e.symm p)) : ℂ) * U a (e.symm p) * ((Fintype.card n : ℝ) : ℂ)⁻¹ := by
        rw [CStarMatrix.mul_apply, Finset.sum_eq_single ((π m).symm a)]
        · simp [K, maxCoherentState_apply]
        · intro r _ hr; simp [K, show a ≠ π m r from fun h ↦ hr ((π m).symm_apply_eq.mpr h).symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [CStarMatrix.mul_apply]; simp_rw [hL, CStarMatrix.conjTranspose_apply]
      rw [Finset.sum_eq_single ((π m).symm b)]
      · simp only [K, eqv.symm_apply_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          Equiv.apply_symm_apply, ↓reduceIte, star_mul]
        linear_combination ((Fintype.card n : ℝ) : ℂ)⁻¹ * U a (e.symm p) *
          star (U b (e.symm p)) * hsq (e.symm p)
      · intro q _ hq; simp [K, show b ≠ π m q from fun h ↦ hq ((π m).symm_apply_eq.mpr h).symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard_inv : ((d + 1 : ℕ) : ℂ) * ((Fintype.card n : ℝ) : ℂ)⁻¹ = 1 := by
      rw [← hd', Complex.ofReal_natCast]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simp_rw [← mul_assoc, hcard_inv, one_mul]
    exact (e.symm.sum_comp fun k ↦ (lam k : ℂ) * U a k * star (U b k)).trans
      (hB.apply_eq_sum_eigenvalues a b).symm

/-- Every density matrix $\rho$ can be deterministically prepared from `maxCoherentState n` by an
incoherent operation. -/
theorem exists_isIO_map_maxCoherentState_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ∃ Φ : QuantumChannel n n, IsIO Φ ∧ Φ (maxCoherentState n) = ρ := by
  obtain ⟨Φ, hsio, hmap⟩ := exists_isSIO_map_maxCoherentState_eq hρ
  exact ⟨Φ, hsio.isIO, hmap⟩

/-- Every density matrix $\rho$ can be deterministically prepared from `maxCoherentState n` by a
dephasing-covariant incoherent operation. -/
theorem exists_isDIO_map_maxCoherentState_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ∃ Φ : QuantumChannel n n, IsDIO Φ ∧ Φ (maxCoherentState n) = ρ := by
  obtain ⟨Φ, hsio, hmap⟩ := exists_isSIO_map_maxCoherentState_eq hρ
  exact ⟨Φ, hsio.isDIO, hmap⟩

/-- Every density matrix $\rho$ can be deterministically prepared from `maxCoherentState n` by a
maximally incoherent operation. -/
theorem exists_isMIO_map_maxCoherentState_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ∃ Φ : QuantumChannel n n, IsMIO Φ ∧ Φ (maxCoherentState n) = ρ := by
  obtain ⟨Φ, hsio, hmap⟩ := exists_isSIO_map_maxCoherentState_eq hρ
  exact ⟨Φ, hsio.isMIO, hmap⟩

end StatePreparation

end Papers.arxiv_2404_14323
