module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Floquet Space-Time Duality and Transfer Matrix Formalism

Formalizes the space-time duality transformation relating the averaged spectral form factor
`K(t, L) = \mathbb{E}[|\mathrm{tr}(\mathbb{U}^t)|^2]` to `\mathrm{Re}(\mathrm{tr}(\mathcal{T}^L))`
for the space transfer matrix `sffTransferMatrix` (Section 2, `sec:setting`, Eqs. `eq:SFFU`,
`eq:SFFaveout`, `eq:transfermat`, `eq:SFFTM2`) of `arXiv:2402.19096v2`.

## Main declarations
- `trace_kronecker_conj_eq_norm_trace_sq`, `norm_trace_sq_eq_trace_kronecker_conj`: identity
  `tr(M ⊗ M^*) = ‖tr(M)‖^2` (Eq. `eq:SFFU`).
- `siteShift_mul_evenBrickLayer_left_eq_right`: shift commutation moving left-qubit operators
  to right qubits across `siteShift (2 * t)`.
- `cellForwardTransfer`: single-cell forward spatial transfer matrix `\mathcal{T}_{u,v}`.
- `trace_floquetOperator_pow_eq_cellForwardTransfer`: deterministic space-time duality
  `tr(\mathbb{U}^t) = tr(\mathcal{T}_0 \cdots \mathcal{T}_{L-1})` (Eq. `eq:SFFaveout`).
- `exactSFFTransferMatrix`, `spectralFormFactor_eq_exactSFFTransferMatrix_trace_pow`:
  unconditional transfer-matrix representation `K(t, L) = Re(tr(T_{exact}^L))`.
- `spectralFormFactor_eq_sffTransferMatrix_trace_pow`: space-time duality transfer-matrix theorem
  `K(t, L) = Re(tr(\mathcal{T}^L))` (Eqs. `eq:transfermat` and `eq:SFFTM2`).

## Source correspondence
- `arxiv_2.tex` (`arXiv:2402.19096v2`), Sec. 2
  (`sec:setting`, Eqs. `eq:SFFU`, `eq:SFFaveout`, `eq:transfermat`, `eq:SFFTM2`).
-/

public section

open Matrix Complex MeasureTheory
open scoped Kronecker

namespace Papers.arxiv_2402_19096

/-! ### Section 1: Trace Kronecker Identity and Shift Commutation -/

/-- Squared trace identity `tr(M ⊗ M^*) = ‖tr(M)‖^2` over `ℂ` (Eq. `eq:SFFU`). -/
theorem trace_kronecker_conj_eq_norm_trace_sq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    (M ⊗ₖ conjMat M).trace = ((‖M.trace‖ ^ 2 : ℝ) : ℂ) := by
  have htr : (M ⊗ₖ conjMat M).trace = M.trace * star M.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, conjMat_apply, Finset.sum_mul, Finset.mul_sum, star_sum]
    exact Finset.sum_comm
  rw [htr, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Real squared trace norm `‖tr(M)‖^2 = Re(tr(M ⊗ M^*))` (Eq. `eq:SFFU`). -/
theorem norm_trace_sq_eq_trace_kronecker_conj {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    ‖M.trace‖ ^ 2 = ((M ⊗ₖ conjMat M).trace).re := by
  rw [trace_kronecker_conj_eq_norm_trace_sq, Complex.ofReal_re]

private lemma siteShift_mul_apply {n : ℕ} [NeZero n]
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (σ τ : Fin n → Fin 2) :
    (siteShift n * M) σ τ = M (fun i ↦ σ (i - 1)) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ σ (i - 1))]
  · have heq : σ = fun i ↦ σ (i + 1 - 1) := funext fun i ↦ by rw [add_sub_cancel_right]
    rw [siteShift_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heq h), one_mul]
  · intro ρ _ hne
    have hne' : σ ≠ fun i ↦ ρ (i + 1) := fun heq ↦ hne (funext fun i ↦ by
      have hcon := congr_fun heq (i - 1); rw [sub_add_cancel] at hcon; exact hcon.symm)
    rw [siteShift_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private lemma mul_siteShift_apply {n : ℕ} [NeZero n]
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (σ τ : Fin n → Fin 2) :
    (M * siteShift n) σ τ = M σ (fun i ↦ τ (i + 1)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ τ (i + 1))]
  · rw [siteShift_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
  · intro ρ _ hne
    rw [siteShift_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private lemma siteShift_conjTranspose_mul_apply {n : ℕ} [NeZero n]
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (σ τ : Fin n → Fin 2) :
    ((siteShift n)ᴴ * M) σ τ = M (fun i ↦ σ (i + 1)) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ σ (i + 1))]
  · rw [siteShift_conjTranspose_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  · intro ρ _ hne
    rw [siteShift_conjTranspose_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private lemma mul_siteShift_conjTranspose_apply {n : ℕ} [NeZero n]
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (σ τ : Fin n → Fin 2) :
    (M * (siteShift n)ᴴ) σ τ = M σ (fun i ↦ τ (i - 1)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ τ (i - 1))]
  · have heq : τ = fun i ↦ τ (i + 1 - 1) := funext fun i ↦ by rw [add_sub_cancel_right]
    rw [siteShift_conjTranspose_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heq h), mul_one]
  · intro ρ _ hne
    have hne' : τ ≠ fun i ↦ ρ (i + 1) := fun heq ↦ hne (funext fun i ↦ by
      have hcon := congr_fun heq (i - 1); rw [sub_add_cancel] at hcon; exact hcon.symm)
    rw [siteShift_conjTranspose_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private def evenIdx {t : ℕ} (j : Fin t) : Fin (2 * t) := ⟨2 * j.1, by omega⟩
private def oddIdx {t : ℕ} (j : Fin t) : Fin (2 * t) := ⟨2 * j.1 + 1, by omega⟩

private lemma evenIdx_add_one {t : ℕ} [NeZero t] (j : Fin t) :
    evenIdx j + 1 = oddIdx j := by
  apply Fin.ext
  have ht : 0 < t := NeZero.pos t
  have h1 : (1 : Fin (2 * t)).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * t)
  simp only [Fin.val_add, evenIdx, oddIdx, h1]
  exact Nat.mod_eq_of_lt (by omega)

private lemma oddIdx_add_one {t : ℕ} [NeZero t] (j : Fin t) :
    oddIdx j + 1 = evenIdx (j + 1) := by
  apply Fin.ext
  have ht : 0 < t := NeZero.pos t
  have h1 : (1 : Fin (2 * t)).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * t)
  have h1t : (1 : Fin t).1 = 1 % t := rfl
  simp only [Fin.val_add, oddIdx, evenIdx, h1, h1t]
  rw [show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by ring, Nat.mul_mod_mul_left]
  by_cases h : t = 1
  · subst h; omega
  · rw [Nat.mod_eq_of_lt (by omega : 1 < t)]

private lemma evenIdx_sub_one {t : ℕ} [NeZero t] (j : Fin t) :
    evenIdx j - 1 = oddIdx (j - 1) := by
  rw [sub_eq_iff_eq_add, oddIdx_add_one, sub_add_cancel]

private lemma oddIdx_sub_one {t : ℕ} [NeZero t] (j : Fin t) :
    oddIdx j - 1 = evenIdx j := by
  rw [sub_eq_iff_eq_add, evenIdx_add_one]

/-- Shifting a column of single-qubit gates `(A ⊗ 1)^{\otimes t}` by one step moves `A` from
even sites to odd sites: `\Pi_{2t} (A \otimes 1)^{\otimes t} = (1 \otimes A)^{\otimes t} \Pi_{2t}`.
-/
theorem siteShift_mul_evenBrickLayer_left_eq_right (t : ℕ) [NeZero t]
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    siteShift (2 * t) *
        evenBrickLayer (fun _ : Fin t ↦ A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) *
        siteShift (2 * t) := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  ext σ τ
  rw [siteShift_mul_apply, mul_siteShift_apply, evenBrickLayer_apply, evenBrickLayer_apply]
  have hpairL : ∀ j : Fin t,
      pairEquiv t (fun i ↦ σ (i - 1)) j = (σ (oddIdx (j - 1)), σ (evenIdx j)) := fun j ↦ by
    rw [pairEquiv_apply]; change (σ (evenIdx j - 1), σ (oddIdx j - 1)) = _
    rw [evenIdx_sub_one, oddIdx_sub_one]
  have hpairR : ∀ j : Fin t,
      pairEquiv t (fun i ↦ τ (i + 1)) j = (τ (oddIdx j), τ (evenIdx (j + 1))) := fun j ↦ by
    rw [pairEquiv_apply]; change (τ (evenIdx j + 1), τ (oddIdx j + 1)) = _
    rw [evenIdx_add_one, oddIdx_add_one]
  have hpairEq : ∀ (f : Fin (2 * t) → Fin 2) (j : Fin t),
      pairEquiv t f j = (f (evenIdx j), f (oddIdx j)) := fun _ _ ↦ pairEquiv_apply _ _ _
  simp_rw [hpairL, hpairR, hpairEq, Matrix.kroneckerMap_apply]
  change (∏ j : Fin t, A (σ (oddIdx (j - 1))) (τ (evenIdx j)) *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ (evenIdx j)) (τ (oddIdx j))) =
    ∏ j : Fin t, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ (evenIdx j)) (τ (oddIdx j)) *
      A (σ (oddIdx j)) (τ (evenIdx (j + 1)))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_comm]
  congr 1
  refine Fintype.prod_equiv (Equiv.subRight (1 : Fin t)) _ _ fun j ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]

private lemma evenBrickLayer_left_mul_siteShift_conjTranspose (t : ℕ) [NeZero t]
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    evenBrickLayer (fun _ : Fin t ↦ A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (siteShift (2 * t))ᴴ =
      (siteShift (2 * t))ᴴ *
        evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hS := siteShift_mem_unitaryGroup (2 * t)
  have hSS1 : (siteShift (2 * t))ᴴ * siteShift (2 * t) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hS
  have hSS2 : siteShift (2 * t) * (siteShift (2 * t))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hS
  calc evenBrickLayer (fun _ : Fin t ↦ A ⊗ₖ 1) * (siteShift (2 * t))ᴴ
      = ((siteShift (2 * t))ᴴ * siteShift (2 * t)) *
          evenBrickLayer (fun _ : Fin t ↦ A ⊗ₖ 1) * (siteShift (2 * t))ᴴ := by
        rw [hSS1, Matrix.one_mul]
    _ = (siteShift (2 * t))ᴴ *
          (siteShift (2 * t) * evenBrickLayer (fun _ : Fin t ↦ A ⊗ₖ 1)) *
          (siteShift (2 * t))ᴴ := by simp only [Matrix.mul_assoc]
    _ = (siteShift (2 * t))ᴴ *
          (evenBrickLayer (fun _ : Fin t ↦ 1 ⊗ₖ A) * siteShift (2 * t)) *
          (siteShift (2 * t))ᴴ := by rw [siteShift_mul_evenBrickLayer_left_eq_right]
    _ = (siteShift (2 * t))ᴴ * evenBrickLayer (fun _ : Fin t ↦ 1 ⊗ₖ A) *
          (siteShift (2 * t) * (siteShift (2 * t))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (siteShift (2 * t))ᴴ * evenBrickLayer (fun _ : Fin t ↦ 1 ⊗ₖ A) := by
        rw [hSS2, Matrix.mul_one]

/-! ### Section 2: Deterministic Space-Time Duality (`eq:SFFaveout`) -/

/-- Single-cell forward spatial transfer matrix `\mathcal{T}_{u,v}` acting on the `2t`-qubit
forward time lattice (Fig. `fig:SFF`, Eq. `eq:SFFaveout`). -/
def cellForwardTransfer (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (uO vO uE vE : Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) [NeZero t] :
    Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  evenBrickLayer (fun _ : Fin t ↦ uOᵀ ⊗ₖ 1) *
    evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V) *
    evenBrickLayer (fun _ : Fin t ↦ vO ⊗ₖ 1) *
    siteShift (2 * t) *
    evenBrickLayer (fun _ : Fin t ↦ uEᵀ ⊗ₖ 1) *
    evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) *
    evenBrickLayer (fun _ : Fin t ↦ vE ⊗ₖ 1) *
    (siteShift (2 * t))ᴴ

/-- Definitional expansion of `cellForwardTransfer`. -/
lemma cellForwardTransfer_def (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (uO vO uE vE : Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) [NeZero t] :
    cellForwardTransfer V W uO vO uE vE t =
      have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
      evenBrickLayer (fun _ : Fin t ↦ uOᵀ ⊗ₖ 1) *
        evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V) *
        evenBrickLayer (fun _ : Fin t ↦ vO ⊗ₖ 1) *
        siteShift (2 * t) *
        evenBrickLayer (fun _ : Fin t ↦ uEᵀ ⊗ₖ 1) *
        evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) *
        evenBrickLayer (fun _ : Fin t ↦ vE ⊗ₖ 1) *
        (siteShift (2 * t))ᴴ := by rfl

private lemma list_ofFn_prod_apply {Y : Type*} [Fintype Y] [DecidableEq Y]
    (n : ℕ) (A : Fin n → Matrix Y Y ℂ) (r s : Y) :
    (List.ofFn A).prod r s =
      ∑ f : {f : Fin (n + 1) → Y // f 0 = r ∧ f (Fin.last n) = s},
        ∏ i : Fin n, A i (f.1 i.castSucc) (f.1 i.succ) := by
  induction n generalizing r s with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty]
    by_cases hrs : r = s
    · subst hrs
      have : Unique {f : Fin 1 → Y // f 0 = r ∧ f (Fin.last 0) = r} :=
        ⟨⟨fun _ ↦ r, rfl, rfl⟩, fun ⟨f, hf0, _⟩ ↦
          Subtype.ext (funext fun i ↦ by fin_cases i; exact hf0)⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Fintype.sum_unique]
    · have : IsEmpty {f : Fin 1 → Y // f 0 = r ∧ f (Fin.last 0) = s} :=
        ⟨fun ⟨f, h0, h1⟩ ↦ hrs (h0.symm.trans h1)⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrs), Fintype.sum_empty]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    have hsig :
        (∑ x : Y, ∑ g : {g : Fin (n + 1) → Y // g 0 = x ∧ g (Fin.last n) = s},
          A 0 r x * ∏ i : Fin n, A i.succ (g.1 i.castSucc) (g.1 i.succ)) =
        ∑ p : (Σ y : Y, {g : Fin (n + 1) → Y // g 0 = y ∧ g (Fin.last n) = s}),
          A 0 r p.1 * ∏ i : Fin n, A i.succ (p.2.1 i.castSucc) (p.2.1 i.succ) :=
      (Fintype.sum_sigma (fun p :
          (Σ y : Y, {g : Fin (n + 1) → Y // g 0 = y ∧ g (Fin.last n) = s}) ↦
        A 0 r p.1 * ∏ i : Fin n, A i.succ (p.2.1 i.castSucc) (p.2.1 i.succ))).symm
    rw [hsig]
    let φ : (Σ y : Y, {g : Fin (n + 1) → Y // g 0 = y ∧ g (Fin.last n) = s}) →
        {f : Fin (n + 2) → Y // f 0 = r ∧ f (Fin.last (n + 1)) = s} :=
      fun ⟨_, g⟩ ↦ ⟨Fin.cons r g.1, rfl, by rw [← Fin.succ_last, Fin.cons_succ]; exact g.2.2⟩
    refine Fintype.sum_bijective φ ⟨?_, ?_⟩ _ _ fun ⟨y, g⟩ ↦ ?_
    · rintro ⟨y₁, g₁⟩ ⟨y₂, g₂⟩ h
      have hg : g₁.1 = g₂.1 := funext fun i ↦ by
        simpa [φ] using congrFun (congrArg Subtype.val h) i.succ
      have hy : y₁ = y₂ := g₁.2.1.symm.trans ((congrFun hg 0).trans g₂.2.1)
      subst hy; congr 1; exact Subtype.ext hg
    · intro f
      refine ⟨⟨f.1 1, ⟨fun i ↦ f.1 i.succ, rfl, f.2.2⟩⟩, Subtype.ext (funext fun k ↦ ?_)⟩
      refine Fin.cases ?_ (fun i ↦ rfl) k
      exact f.2.1.symm
    · dsimp only [φ]
      rw [Fin.prod_univ_succ]
      have h0 : (Fin.cons r g.1 : Fin (n + 2) → Y) (0 : Fin (n + 1)).castSucc = r := by simp
      have h1 : (Fin.cons r g.1 : Fin (n + 2) → Y) (0 : Fin (n + 1)).succ = y := g.2.1
      rw [h0, h1]; rfl

private lemma trace_list_ofFn_prod {Y : Type*} [Fintype Y] [DecidableEq Y]
    (n : ℕ) [NeZero n] (A : Fin n → Matrix Y Y ℂ) :
    (List.ofFn A).prod.trace =
      ∑ p : Fin n → Y, ∏ i : Fin n, A i (p i) (p (i + 1)) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, list_ofFn_prod_apply]
  have hsig :
      (∑ x : Y, ∑ f : {f : Fin (n + 1) → Y // f 0 = x ∧ f (Fin.last n) = x},
        ∏ i : Fin n, A i (f.1 i.castSucc) (f.1 i.succ)) =
      ∑ p : (Σ r : Y, {f : Fin (n + 1) → Y // f 0 = r ∧ f (Fin.last n) = r}),
        ∏ i : Fin n, A i (p.2.1 i.castSucc) (p.2.1 i.succ) :=
    (Fintype.sum_sigma (fun p :
        (Σ r : Y, {f : Fin (n + 1) → Y // f 0 = r ∧ f (Fin.last n) = r}) ↦
      ∏ i : Fin n, A i (p.2.1 i.castSucc) (p.2.1 i.succ))).symm
  rw [hsig]
  have hn : 0 < n := NeZero.pos n
  let next (p : Fin n → Y) (k : Fin (n + 1)) : Y :=
    if hk : k.1 < n then p ⟨k.1, hk⟩ else p ⟨0, hn⟩
  have hnext_cast : ∀ p (i : Fin n), next p i.castSucc = p i := fun p i ↦ by
    dsimp [next]; simp [i.isLt]
  let ψ : (Σ r : Y, {f : Fin (n + 1) → Y // f 0 = r ∧ f (Fin.last n) = r}) → (Fin n → Y) :=
    fun ⟨_, f⟩ i ↦ f.1 i.castSucc
  refine Fintype.sum_bijective ψ ⟨?_, ?_⟩ _ _ fun ⟨r, f⟩ ↦ ?_
  · rintro ⟨r₁, f₁⟩ ⟨r₂, f₂⟩ h
    have hcast : ∀ i : Fin n, f₁.1 i.castSucc = f₂.1 i.castSucc := fun i ↦ congrFun h i
    have hr : r₁ = r₂ := f₁.2.1.symm.trans ((hcast ⟨0, hn⟩).trans f₂.2.1)
    subst hr; congr 1; apply Subtype.ext; funext k
    by_cases hk : k.1 < n
    · exact hcast ⟨k.1, hk⟩
    · have hk_eq : k = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      subst hk_eq; exact f₁.2.2.trans f₂.2.2.symm
  · intro p
    refine ⟨⟨p ⟨0, hn⟩, ⟨next p, by simp [next, hn], by simp [next]⟩⟩, funext fun i ↦ ?_⟩
    exact hnext_cast p i
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    change A i (f.1 i.castSucc) (f.1 i.succ) = A i (f.1 i.castSucc) (f.1 (i + 1).castSucc)
    congr 1
    by_cases h : i.1 + 1 < n
    · have hi1 : (i + 1 : Fin n).1 = i.1 + 1 := by
        rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt h]
      exact congrArg f.1 (Fin.ext (by simp [hi1]))
    · have hi : i.1 + 1 = n := by omega
      have hi1 : i + 1 = ⟨0, hn⟩ := by
        ext
        rw [Fin.val_add, Fin.val_one' n]
        by_cases hn1 : n = 1
        · subst hn1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < n), hi, Nat.mod_self]
      have hisucc : i.succ = Fin.last n := Fin.ext (by simp [hi])
      have h0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
      rw [hisucc, hi1, h0, f.2.2, f.2.1]

private lemma trace_pow_pos_eq_sum_prod {Y : Type*} [Fintype Y] [DecidableEq Y]
    (M : Matrix Y Y ℂ) (t : ℕ) [NeZero t] :
    (M ^ t).trace = ∑ p : Fin t → Y, ∏ k : Fin t, M (p (k + 1)) (p k) := by
  let A : Fin t → Matrix Y Y ℂ := fun _ ↦ M
  have hpow : M ^ t = (List.ofFn A).prod := by
    change M ^ t = (List.ofFn (fun _ : Fin t ↦ M)).prod
    rw [List.ofFn_const, List.prod_replicate]
  rw [hpow, trace_list_ofFn_prod t A]
  let revP : (Fin t → Y) ≃ (Fin t → Y) :=
    { toFun := fun p k ↦ p (-k)
      invFun := fun p k ↦ p (-k)
      left_inv := fun p ↦ funext fun k ↦ by simp
      right_inv := fun p ↦ funext fun k ↦ by simp }
  let revK : Fin t ≃ Fin t :=
    { toFun := fun k ↦ -k - 1
      invFun := fun k ↦ -k - 1
      left_inv := fun k ↦ by simp
      right_inv := fun k ↦ by simp }
  refine Fintype.sum_equiv revP _ _ fun p ↦ ?_
  refine Fintype.prod_equiv revK _ _ fun k ↦ ?_
  dsimp [A, revP, revK]
  congr 2
  · rw [sub_add_cancel, neg_neg]
  · rw [neg_sub, sub_neg_eq_add, add_comm]

private def timeGridEquiv (t : ℕ) :
    (Fin (2 * t) → Fin 2) ≃ (Fin t → Fin 2) × (Fin t → Fin 2) where
  toFun σ := (fun k ↦ σ (evenIdx k), fun k ↦ σ (oddIdx k))
  invFun p i :=
    if i.1 % 2 = 0 then p.1 ⟨i.1 / 2, by omega⟩ else p.2 ⟨i.1 / 2, by omega⟩
  left_inv σ := by
    ext1 ⟨i, hi⟩
    by_cases hm : i % 2 = 0
    · simp only [hm, ↓reduceIte]; congr 1; ext; dsimp [evenIdx]; omega
    · simp only [hm, ↓reduceIte]; congr 1; ext; dsimp [oddIdx]; omega
  right_inv p := by
    ext k
    · simp [evenIdx]
    · have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
      simp [oddIdx, hd]

private lemma timeGridEquiv_symm_evenIdx (t : ℕ) (e o : Fin t → Fin 2) (k : Fin t) :
    (timeGridEquiv t).symm (e, o) (evenIdx k) = e k := by
  simp [timeGridEquiv, evenIdx]

private lemma timeGridEquiv_symm_oddIdx (t : ℕ) (e o : Fin t → Fin 2) (k : Fin t) :
    (timeGridEquiv t).symm (e, o) (oddIdx k) = o k := by
  have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
  simp [timeGridEquiv, oddIdx, hd]

private lemma cellForwardTransfer_eq_reshuffled
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (uO vO uE vE : Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) [NeZero t] :
    cellForwardTransfer V W uO vO uE vE t =
      have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
      evenBrickLayer (fun _ : Fin t ↦ reshuffleGate (V * (uO ⊗ₖ vO))) *
        siteShift (2 * t) *
        evenBrickLayer (fun _ : Fin t ↦ reshuffleGate (W * (uE ⊗ₖ vE))) *
        (siteShift (2 * t))ᴴ := by
  rw [cellForwardTransfer_def]
  simp only [reshuffleGate_mul_kronecker, ← evenBrickLayer_mul, Matrix.mul_assoc]

private lemma cellForward_reshuffle_apply
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (t : ℕ) [NeZero t] (α β : Fin (2 * t) → Fin 2) :
    (have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
     evenBrickLayer (fun _ : Fin t ↦ reshuffleGate A) * siteShift (2 * t) *
       evenBrickLayer (fun _ : Fin t ↦ reshuffleGate B) * (siteShift (2 * t))ᴴ) α β =
      ∑ e : Fin t → Fin 2, ∑ o : Fin t → Fin 2,
        ∏ k : Fin t,
          A (α (oddIdx k), o k) (α (evenIdx k), e k) *
            B (e k, β (evenIdx k)) (o (k - 1), β (oddIdx (k - 1))) := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hcf :
      evenBrickLayer (fun _ : Fin t ↦ reshuffleGate A) * siteShift (2 * t) *
          evenBrickLayer (fun _ : Fin t ↦ reshuffleGate B) * (siteShift (2 * t))ᴴ =
        evenBrickLayer (fun _ : Fin t ↦ reshuffleGate A) *
          (siteShift (2 * t) * evenBrickLayer (fun _ : Fin t ↦ reshuffleGate B) *
            (siteShift (2 * t))ᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [hcf, Matrix.mul_apply]
  have hSB (u : Fin (2 * t) → Fin 2) :
      (siteShift (2 * t) * evenBrickLayer (fun _ : Fin t ↦ reshuffleGate B) *
          (siteShift (2 * t))ᴴ) u β =
        ∏ k : Fin t, B (u (evenIdx k), β (evenIdx k))
          (u (oddIdx (k - 1)), β (oddIdx (k - 1))) := by
    rw [Matrix.mul_apply]
    simp_rw [siteShift_mul_apply]
    have heq (γ : Fin (2 * t) → Fin 2) :
        (β = fun i ↦ γ (i + 1)) ↔ γ = (fun i ↦ β (i - 1)) :=
      ⟨fun h ↦ funext fun i ↦ by rw [h]; simp [sub_add_cancel],
       fun h ↦ funext fun i ↦ by rw [h]; simp [add_sub_cancel_right]⟩
    simp_rw [siteShift_conjTranspose_apply, evenBrickLayer_apply]
    simp only [heq]
    have hsum :
        (∑ γ : Fin (2 * t) → Fin 2,
          (∏ j : Fin t, reshuffleGate B (pairEquiv t (fun i ↦ u (i - 1)) j)
            (pairEquiv t γ j)) *
          if γ = (fun i ↦ β (i - 1)) then (1 : ℂ) else 0) =
        ∏ j : Fin t, reshuffleGate B (pairEquiv t (fun i ↦ u (i - 1)) j)
          (pairEquiv t (fun i ↦ β (i - 1)) j) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pairEquiv_apply, pairEquiv_apply, reshuffleGate_apply]
    have h1 : (⟨2 * k.1, by omega⟩ : Fin (2 * t)) - 1 = oddIdx (k - 1) := by
      change evenIdx k - 1 = oddIdx (k - 1); exact evenIdx_sub_one k
    have h2 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * t)) - 1 = evenIdx k := by
      change oddIdx k - 1 = evenIdx k; exact oddIdx_sub_one k
    rw [h1, h2]
  simp_rw [hSB, evenBrickLayer_apply, pairEquiv_apply, reshuffleGate_apply]
  rw [Fintype.sum_equiv (timeGridEquiv t) _
    (fun p ↦ (∏ k : Fin t, A (α (oddIdx k), p.2 k) (α (evenIdx k), p.1 k)) *
      ∏ k : Fin t, B (p.1 k, β (evenIdx k)) (p.2 (k - 1), β (oddIdx (k - 1)))) fun u ↦ by
      simp [timeGridEquiv, evenIdx, oddIdx]]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Space-time duality trace identity (Fig. `fig:SFF`, Eq. `eq:SFFaveout`):
`\mathrm{tr}(\mathbb{U}^t) = \mathrm{tr}(\mathcal{T}_{v_0, u_0} \cdots
\mathcal{T}_{v_{L-1}, u_{L-1}})`. -/
theorem trace_floquetOperator_pow_eq_cellForwardTransfer (L t : ℕ) [NeZero L] [NeZero t]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (uOdd vOdd uEven vEven : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    ((floquetOperator L V W uOdd vOdd uEven vEven) ^ t).trace =
      (List.ofFn fun x : Fin L ↦
        cellForwardTransfer V W (uOdd x) (vOdd x) (uEven x) (vEven x) t).prod.trace := by
  let GV : Fin L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun x ↦ V * (uOdd x ⊗ₖ vOdd x)
  let GW : Fin L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun x ↦ W * (uEven x ⊗ₖ vEven x)
  have hcell :
      (fun x : Fin L ↦ cellForwardTransfer V W (uOdd x) (vOdd x) (uEven x) (vEven x) t) =
        fun x : Fin L ↦
          have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
          evenBrickLayer (fun _ : Fin t ↦ reshuffleGate (GV x)) * siteShift (2 * t) *
            evenBrickLayer (fun _ : Fin t ↦ reshuffleGate (GW x)) * (siteShift (2 * t))ᴴ :=
    funext fun x ↦ cellForwardTransfer_eq_reshuffled V W (uOdd x) (vOdd x) (uEven x) (vEven x) t
  rw [hcell, floquetOperator_def, trace_pow_pos_eq_sum_prod, trace_list_ofFn_prod]
  have hL_prod (σ τ : Fin (2 * L) → Fin 2) :
      oddBrickLayer GW τ σ =
        ∏ x : Fin L, GW x (τ (oddIdx x), τ (evenIdx (x + 1)))
          (σ (oddIdx x), σ (evenIdx (x + 1))) := by
    rw [oddBrickLayer_def, Matrix.mul_assoc, siteShift_conjTranspose_mul_apply,
      mul_siteShift_apply, evenBrickLayer_apply]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [pairEquiv_apply, pairEquiv_apply]
    change GW x (τ (evenIdx x + 1), τ (oddIdx x + 1))
        (σ (evenIdx x + 1), σ (oddIdx x + 1)) = _
    rw [evenIdx_add_one, oddIdx_add_one]
  have hLHS :
      (∑ σ : Fin t → Fin (2 * L) → Fin 2,
        ∏ k : Fin t, (evenBrickLayer GV * oddBrickLayer GW) (σ (k + 1)) (σ k)) =
      ∑ p : (Fin t → Fin (2 * L) → Fin 2) × (Fin t → Fin (2 * L) → Fin 2),
        ∏ x : Fin L, ∏ k : Fin t,
          GV x (p.1 (k + 1) (evenIdx x), p.1 (k + 1) (oddIdx x))
            (p.2 k (evenIdx x), p.2 k (oddIdx x)) *
          GW x (p.2 k (oddIdx x), p.2 k (evenIdx (x + 1)))
            (p.1 k (oddIdx x), p.1 k (evenIdx (x + 1))) := by
    have hmul : ∀ σ : Fin t → Fin (2 * L) → Fin 2,
        (∏ k : Fin t, (evenBrickLayer GV * oddBrickLayer GW) (σ (k + 1)) (σ k)) =
        ∑ τ : Fin t → Fin (2 * L) → Fin 2,
          ∏ k : Fin t, evenBrickLayer GV (σ (k + 1)) (τ k) * oddBrickLayer GW (τ k) (σ k) :=
      fun σ ↦ by
        simp_rw [Matrix.mul_apply]
        exact Fintype.prod_sum fun k y ↦
          evenBrickLayer GV (σ (k + 1)) y * oddBrickLayer GW y (σ k)
    simp_rw [hmul]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    have hterm : ∀ k : Fin t,
        evenBrickLayer GV (σ (k + 1)) (τ k) * oddBrickLayer GW (τ k) (σ k) =
        ∏ x : Fin L,
          GV x (σ (k + 1) (evenIdx x), σ (k + 1) (oddIdx x))
            (τ k (evenIdx x), τ k (oddIdx x)) *
          GW x (τ k (oddIdx x), τ k (evenIdx (x + 1)))
            (σ k (oddIdx x), σ k (evenIdx (x + 1))) := fun k ↦ by
      rw [evenBrickLayer_apply, hL_prod (σ k) (τ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [pairEquiv_apply, pairEquiv_apply]
      rfl
    simp_rw [hterm]
    exact Finset.prod_comm
  have hRHS :
      (∑ p : Fin L → Fin (2 * t) → Fin 2,
        ∏ x : Fin L,
          (have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
           evenBrickLayer (fun _ : Fin t ↦ reshuffleGate (GV x)) * siteShift (2 * t) *
             evenBrickLayer (fun _ : Fin t ↦ reshuffleGate (GW x)) * (siteShift (2 * t))ᴴ)
            (p x) (p (x + 1))) =
      ∑ q : (Fin L → Fin (2 * t) → Fin 2) ×
          ((Fin L → Fin t → Fin 2) × (Fin L → Fin t → Fin 2)),
        ∏ x : Fin L, ∏ k : Fin t,
          GV x (q.1 x (oddIdx k), q.2.2 x k) (q.1 x (evenIdx k), q.2.1 x k) *
          GW x (q.2.1 x k, q.1 (x + 1) (evenIdx k))
            (q.2.2 x (k - 1), q.1 (x + 1) (oddIdx (k - 1))) := by
    simp_rw [cellForward_reshuffle_apply]
    have hpull : ∀ p : Fin L → Fin (2 * t) → Fin 2,
        (∏ x : Fin L, ∑ e : Fin t → Fin 2, ∑ o : Fin t → Fin 2, ∏ k : Fin t,
          GV x (p x (oddIdx k), o k) (p x (evenIdx k), e k) *
            GW x (e k, p (x + 1) (evenIdx k)) (o (k - 1), p (x + 1) (oddIdx (k - 1)))) =
        ∑ e : Fin L → Fin t → Fin 2, ∑ o : Fin L → Fin t → Fin 2, ∏ x : Fin L, ∏ k : Fin t,
          GV x (p x (oddIdx k), o x k) (p x (evenIdx k), e x k) *
            GW x (e x k, p (x + 1) (evenIdx k))
              (o x (k - 1), p (x + 1) (oddIdx (k - 1))) := fun p ↦ by
      rw [Fintype.prod_sum (fun x (e : Fin t → Fin 2) ↦ ∑ o : Fin t → Fin 2, ∏ k : Fin t,
        GV x (p x (oddIdx k), o k) (p x (evenIdx k), e k) *
          GW x (e k, p (x + 1) (evenIdx k)) (o (k - 1), p (x + 1) (oddIdx (k - 1))))]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      exact Fintype.prod_sum (fun x (o : Fin t → Fin 2) ↦ ∏ k : Fin t,
        GV x (p x (oddIdx k), o k) (p x (evenIdx k), e x k) *
          GW x (e x k, p (x + 1) (evenIdx k)) (o (k - 1), p (x + 1) (oddIdx (k - 1))))
    simp_rw [hpull]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact Fintype.sum_prod_type _
  rw [hLHS, hRHS]
  let bij :
      ((Fin t → Fin (2 * L) → Fin 2) × (Fin t → Fin (2 * L) → Fin 2)) ≃
      ((Fin L → Fin (2 * t) → Fin 2) ×
        ((Fin L → Fin t → Fin 2) × (Fin L → Fin t → Fin 2))) :=
    { toFun := fun ⟨σ, τ⟩ ↦
        (fun x ↦ (timeGridEquiv t).symm
            (fun k ↦ τ k (evenIdx x), fun k ↦ σ (k + 1) (evenIdx x)),
         (fun x k ↦ τ k (oddIdx x), fun x k ↦ σ (k + 1) (oddIdx x)))
      invFun := fun ⟨p, e, o⟩ ↦
        (fun k ↦ (timeGridEquiv L).symm
            (fun x ↦ p x (oddIdx (k - 1)), fun x ↦ o x (k - 1)),
         fun k ↦ (timeGridEquiv L).symm
            (fun x ↦ p x (evenIdx k), fun x ↦ e x k))
      left_inv := fun ⟨σ, τ⟩ ↦ by
        refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
        · apply (timeGridEquiv L).injective
          rw [Equiv.apply_symm_apply]
          refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
          · dsimp only
            rw [timeGridEquiv_symm_oddIdx, sub_add_cancel]; rfl
          · dsimp only
            rw [sub_add_cancel]; rfl
        · apply (timeGridEquiv L).injective
          rw [Equiv.apply_symm_apply]
          refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
          · dsimp only; rw [timeGridEquiv_symm_evenIdx]; rfl
          · rfl
      right_inv := fun ⟨p, e, o⟩ ↦ by
        refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ funext fun k ↦ ?_)
            (funext fun x ↦ funext fun k ↦ ?_))
        · apply (timeGridEquiv t).injective
          rw [Equiv.apply_symm_apply]
          refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
          · dsimp only; rw [timeGridEquiv_symm_evenIdx]; rfl
          · dsimp only
            rw [timeGridEquiv_symm_evenIdx, add_sub_cancel_right]; rfl
        · dsimp only; exact timeGridEquiv_symm_oddIdx L _ _ x
        · dsimp only
          rw [timeGridEquiv_symm_oddIdx, add_sub_cancel_right] }
  refine Fintype.sum_equiv bij _ _ fun ⟨σ, τ⟩ ↦ ?_
  refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only [bij, Equiv.coe_fn_mk]
  rw [timeGridEquiv_symm_oddIdx, timeGridEquiv_symm_evenIdx, timeGridEquiv_symm_evenIdx,
    timeGridEquiv_symm_oddIdx, sub_add_cancel]

/-! ### Section 3: Ensemble-Averaged SFF Transfer Matrix & Disorder Channel Contractivity -/

private lemma list_prod_kronecker_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : List (Matrix ι ι ℂ)) :
    A.prod ⊗ₖ conjMat A.prod = (A.map fun M ↦ M ⊗ₖ conjMat M).prod := by
  induction A with
  | nil => simp
  | cons M Ms ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, conjMat_mul,
      Matrix.mul_kronecker_mul, ih]

/-- Unconditional averaged single-cell SFF transfer matrix `T_{exact} = \mathbb{E}[T_{v,u} \otimes
T_{v,u}^*]` over an i.i.d. tuple `(u_o, v_o, u_e, v_e) \sim \mu^{\otimes 4}` without symmetry
assumptions on `\mu`. -/
noncomputable def exactSFFTransferMatrix {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t] (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) (uOdd vOdd uEven vEven : Ω → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
  matrixExpectation (μ.prod (μ.prod (μ.prod μ))) fun ω ↦
    let T := cellForwardTransfer V W (uOdd ω.1) (vOdd ω.2.1) (uEven ω.2.2.1) (vEven ω.2.2.2) t
    T ⊗ₖ conjMat T

lemma exactSFFTransferMatrix_def {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t] (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) (uOdd vOdd uEven vEven : Ω → Matrix (Fin 2) (Fin 2) ℂ) :
    exactSFFTransferMatrix t V W μ uOdd vOdd uEven vEven =
      matrixExpectation (μ.prod (μ.prod (μ.prod μ))) fun ω ↦
        let T := cellForwardTransfer V W (uOdd ω.1) (vOdd ω.2.1)
          (uEven ω.2.2.1) (vEven ω.2.2.2) t
        T ⊗ₖ conjMat T := by rfl

private lemma unitary_entry_norm_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (i j : m) :
    ‖U i j‖ ≤ 1 := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h1 : (U * Uᴴ) i i = 1 := by simp [hUU]
  have hre : ∑ k : m, ((U i k).re * (U i k).re + (U i k).im * (U i k).im) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_re] using
      congrArg Complex.re h1
  have hsum : ∑ k : m, ‖U i k‖ ^ 2 = (1 : ℝ) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans hre
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hj : ‖U i j‖ ^ 2 ≤ (1 : ℝ) := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

private lemma transpose_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    Uᵀ ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by
    ext i j
    simp
  change Uᵀ * (Uᵀ)ᴴ = 1
  rw [hconj, ← Matrix.transpose_mul, hU', Matrix.transpose_one]

private lemma evenBrickLayer_entry_norm_le_one {t : ℕ}
    {G : Fin t → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hG : ∀ j a b, ‖G j a b‖ ≤ 1) (σ τ : Fin (2 * t) → Fin 2) :
    ‖evenBrickLayer G σ τ‖ ≤ 1 := by
  rw [evenBrickLayer_apply, norm_prod]
  exact (Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ fun j _ ↦ ⟨norm_nonneg _, hG j _ _⟩).2

private lemma kronecker_left_one_entry_norm_le_one {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) (a b : Fin 2 × Fin 2) :
    ‖(g ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) a b‖ ≤ 1 := by
  rw [Matrix.kroneckerMap_apply, norm_mul]
  have h1 : ‖g a.1 b.1‖ ≤ 1 := unitary_entry_norm_le_one hg a.1 b.1
  have h2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 b.2‖ ≤ 1 := by
    by_cases h : a.2 = b.2 <;> simp [Matrix.one_apply, h]
  calc ‖g a.1 b.1‖ * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 b.2‖
      ≤ 1 * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 b.2‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 b.2‖ := one_mul _
    _ ≤ 1 := h2

private lemma kronecker_one_right_entry_norm_le_one {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) (a b : Fin 2 × Fin 2) :
    ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g) a b‖ ≤ 1 := by
  rw [Matrix.kroneckerMap_apply, norm_mul]
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 b.1‖ ≤ 1 := by
    by_cases h : a.1 = b.1 <;> simp [Matrix.one_apply, h]
  have h2 : ‖g a.2 b.2‖ ≤ 1 := unitary_entry_norm_le_one hg a.2 b.2
  calc ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 b.1‖ * ‖g a.2 b.2‖
      ≤ 1 * ‖g a.2 b.2‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖g a.2 b.2‖ := one_mul _
    _ ≤ 1 := h2

private lemma trace_prod_measurable_bounded {Ω : Type*} [MeasurableSpace Ω]
    (t L : ℕ) [NeZero L]
    {F : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ}
    (hF_meas : ∀ i j, Measurable fun ω ↦ F ω i j)
    (hF_bd : ∃ C : ℝ, ∀ ω i j, ‖F ω i j‖ ≤ C) :
    (∀ (p : Fin L → ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))) (x : Fin L),
      Measurable (fun ω ↦ (F ω ⊗ₖ conjMat (F ω)) (p x) (p (x + 1))) ∧
      ∃ B : ℝ, ∀ ω, ‖(F ω ⊗ₖ conjMat (F ω)) (p x) (p (x + 1))‖ ≤ B) := by
  intro p x
  rcases hF_bd with ⟨C, hC⟩
  constructor
  · simp only [Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def]
    exact (hF_meas _ _).mul ((continuous_conj.measurable).comp (hF_meas _ _))
  · refine ⟨max C 0 * max C 0, fun ω ↦ ?_⟩
    simp only [Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
    have h1 := (hC ω (p x).1 (p (x + 1)).1).trans (le_max_left C 0)
    have h2 := (hC ω (p x).2 (p (x + 1)).2).trans (le_max_left C 0)
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right C 0)

private lemma cellForwardTransfer_meas_bd {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t] (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (uOdd vOdd uEven vEven : Ω → Matrix (Fin 2) (Fin 2) ℂ)
    (huO : Measurable uOdd) (hvO : Measurable vOdd)
    (huE : Measurable uEven) (hvE : Measurable vEven)
    (huO_u : ∀ ω, uOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvO_u : ∀ ω, vOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (huE_u : ∀ ω, uEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvE_u : ∀ ω, vEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (∀ i j, Measurable fun ω : Ω × Ω × Ω × Ω ↦
      cellForwardTransfer V W (uOdd ω.1) (vOdd ω.2.1) (uEven ω.2.2.1) (vEven ω.2.2.2) t i j) ∧
    (∃ C : ℝ, ∀ (ω : Ω × Ω × Ω × Ω) i j,
      ‖cellForwardTransfer V W (uOdd ω.1) (vOdd ω.2.1)
        (uEven ω.2.2.1) (vEven ω.2.2.2) t i j‖ ≤ C) := by
  have hmem_meas : ∀ (g : Ω × Ω × Ω × Ω → Matrix (Fin 2) (Fin 2) ℂ),
      Measurable g → ∀ i j, Measurable fun ω ↦
        evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j := by
    intro g hg i j
    simp only [evenBrickLayer_apply, Matrix.kroneckerMap_apply]
    exact Finset.measurable_prod _ fun _ _ ↦
      ((Matrix.measurable_apply.comp hg).mul measurable_const)
  have hmem_measT : ∀ (g : Ω × Ω × Ω × Ω → Matrix (Fin 2) (Fin 2) ℂ),
      Measurable g → ∀ i j, Measurable fun ω ↦
        evenBrickLayer (fun _ : Fin t ↦ (g ω)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j := by
    intro g hg i j
    simp only [evenBrickLayer_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    exact Finset.measurable_prod _ fun _ _ ↦
      ((Matrix.measurable_apply.comp hg).mul measurable_const)
  have hmul_meas : ∀ (A B : Ω × Ω × Ω × Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ),
      (∀ i j, Measurable fun ω ↦ A ω i j) → (∀ i j, Measurable fun ω ↦ B ω i j) →
      ∀ i j, Measurable fun ω ↦ (A ω * B ω) i j := by
    intro A B hA hB i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (hA i k).mul (hB k j)
  constructor
  · intro i j
    have h1 := hmem_measT (fun ω ↦ uOdd ω.1) (huO.comp measurable_fst)
    have h2 : ∀ a b, Measurable fun _ : Ω × Ω × Ω × Ω ↦
        evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V) a b := fun _ _ ↦ measurable_const
    have h3 := hmem_meas (fun ω ↦ vOdd ω.2.1) (hvO.comp (measurable_fst.comp measurable_snd))
    have h4 : ∀ a b, Measurable fun _ : Ω × Ω × Ω × Ω ↦
        siteShift (2 * t) a b := fun _ _ ↦ measurable_const
    have h5 := hmem_measT (fun ω ↦ uEven ω.2.2.1)
      (huE.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have h6 : ∀ a b, Measurable fun _ : Ω × Ω × Ω × Ω ↦
        evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) a b := fun _ _ ↦ measurable_const
    have h7 := hmem_meas (fun ω ↦ vEven ω.2.2.2)
      (hvE.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have h8 : ∀ a b, Measurable fun _ : Ω × Ω × Ω × Ω ↦
        (siteShift (2 * t))ᴴ a b := fun _ _ ↦ measurable_const
    exact hmul_meas _ _ (hmul_meas _ _ (hmul_meas _ _ (hmul_meas _ _
      (hmul_meas _ _ (hmul_meas _ _ (hmul_meas _ _ h1 h2) h3) h4) h5) h6) h7) h8 i j
  · have hmul_bd : ∀ (A B : Ω × Ω × Ω × Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ),
        (∃ C₁ : ℝ, ∀ ω i j, ‖A ω i j‖ ≤ C₁) → (∃ C₂ : ℝ, ∀ ω i j, ‖B ω i j‖ ≤ C₂) →
        ∃ C : ℝ, ∀ ω i j, ‖(A ω * B ω) i j‖ ≤ C := by
      rintro A B ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
      refine ⟨(Fintype.card (Fin (2 * t) → Fin 2) : ℝ) * (max C₁ 0 * max C₂ 0), fun ω i j ↦ ?_⟩
      rw [Matrix.mul_apply]
      calc ‖∑ k, A ω i k * B ω k j‖ ≤ ∑ k, ‖A ω i k * B ω k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (2 * t) → Fin 2, max C₁ 0 * max C₂ 0 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul ((hC₁ ω i k).trans (le_max_left _ _))
              ((hC₂ ω k j).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hunit_bd : ∀ (g : Ω × Ω × Ω × Ω → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ ω, g ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        ∃ C : ℝ, ∀ ω i j,
          ‖evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix _ _ ℂ)) i j‖ ≤ C := fun g hg ↦
      ⟨1, fun ω i j ↦ evenBrickLayer_entry_norm_le_one
        (fun _ a b ↦ kronecker_left_one_entry_norm_le_one (hg ω) a b) i j⟩
    have hconst_bd : ∀ M : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ,
        ∃ C : ℝ, ∀ (_ω : Ω × Ω × Ω × Ω) i j, ‖M i j‖ ≤ C := fun M ↦
      ⟨∑ i, ∑ j, ‖M i j‖, fun _ i j ↦
        (Finset.single_le_sum (fun b _ ↦ norm_nonneg (M i b)) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg (M a b))
            (Finset.mem_univ i))⟩
    have b1 := hunit_bd (fun ω ↦ (uOdd ω.1)ᵀ) (fun ω ↦ transpose_mem_unitaryGroup (huO_u ω.1))
    have b2 := hconst_bd (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V))
    have b3 := hunit_bd (fun ω ↦ vOdd ω.2.1) (fun ω ↦ hvO_u ω.2.1)
    have b4 := hconst_bd (siteShift (2 * t))
    have b5 := hunit_bd (fun ω ↦ (uEven ω.2.2.1)ᵀ)
      (fun ω ↦ transpose_mem_unitaryGroup (huE_u ω.2.2.1))
    have b6 := hconst_bd (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W))
    have b7 := hunit_bd (fun ω ↦ vEven ω.2.2.2) (fun ω ↦ hvE_u ω.2.2.2)
    have b8 := hconst_bd (siteShift (2 * t))ᴴ
    exact hmul_bd _ _ (hmul_bd _ _ (hmul_bd _ _ (hmul_bd _ _ (hmul_bd _ _ (hmul_bd _ _
      (hmul_bd _ _ b1 b2) b3) b4) b5) b6) b7) b8

/-- Unconditional transfer-matrix identity for the averaged spectral form factor:
`K(t, L) = \mathrm{Re}(\mathrm{tr}(T_{exact}^L))`. -/
theorem spectralFormFactor_eq_exactSFFTransferMatrix_trace_pow
    {Ω : Type*} [MeasurableSpace Ω] (t L : ℕ) [NeZero t] [NeZero L]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (uOdd vOdd uEven vEven : Ω → Matrix (Fin 2) (Fin 2) ℂ)
    (huO : Measurable uOdd) (hvO : Measurable vOdd)
    (huE : Measurable uEven) (hvE : Measurable vEven)
    (huO_u : ∀ ω, uOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvO_u : ∀ ω, vOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (huE_u : ∀ ω, uEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvE_u : ∀ ω, vEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    spectralFormFactor t L V W μ uOdd vOdd uEven vEven =
      (((exactSFFTransferMatrix t V W μ uOdd vOdd uEven vEven) ^ L).trace).re := by
  let ν := μ.prod (μ.prod (μ.prod μ))
  let M (ω : Ω × Ω × Ω × Ω) :=
    let T := cellForwardTransfer V W (uOdd ω.1) (vOdd ω.2.1) (uEven ω.2.2.1) (vEven ω.2.2.2) t
    T ⊗ₖ conjMat T
  have hMb := cellForwardTransfer_meas_bd t V W uOdd vOdd uEven vEven huO hvO huE hvE
    huO_u hvO_u huE_u hvE_u
  have hpb := trace_prod_measurable_bounded t L hMb.1 hMb.2
  have hrew : ∀ ω : Fin L → (Ω × Ω × Ω × Ω),
      ‖((floquetOperator L V W (fun x ↦ uOdd (ω x).1) (fun x ↦ vOdd (ω x).2.1)
          (fun x ↦ uEven (ω x).2.2.1) (fun x ↦ vEven (ω x).2.2.2)) ^ t).trace‖ ^ 2 =
        (∑ p : Fin L → ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)),
          ∏ x : Fin L, M (ω x) (p x) (p (x + 1))).re := fun ω ↦ by
    rw [trace_floquetOperator_pow_eq_cellForwardTransfer, norm_trace_sq_eq_trace_kronecker_conj]
    rw [list_prod_kronecker_conj, List.map_ofFn]
    change ((List.ofFn fun x : Fin L ↦ M (ω x)).prod.trace).re = _
    rw [trace_list_ofFn_prod]
  have hint_prod : ∀ p : Fin L → ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)),
      Integrable (fun ω : Fin L → Ω × Ω × Ω × Ω ↦ ∏ x : Fin L, M (ω x) (p x) (p (x + 1)))
        (Measure.pi fun _ ↦ ν) := fun p ↦ by
    refine Integrable.fintype_prod (f := fun x y ↦ M y (p x) (p (x + 1))) fun x ↦ ?_
    obtain ⟨hm, B, hB⟩ := hpb p x
    exact Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hint_re : ∀ p : Fin L → ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)),
      Integrable (fun ω : Fin L → Ω × Ω × Ω × Ω ↦
        (∏ x : Fin L, M (ω x) (p x) (p (x + 1))).re) (Measure.pi fun _ ↦ ν) := fun p ↦
    Complex.reCLM.integrable_comp (hint_prod p)
  rw [spectralFormFactor_def]
  simp_rw [hrew, Complex.re_sum]
  rw [MeasureTheory.integral_finsetSum _ (fun p _ ↦ hint_re p)]
  have hcomm : ∀ p : Fin L → ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)),
      (∫ ω : Fin L → Ω × Ω × Ω × Ω,
        (∏ x : Fin L, M (ω x) (p x) (p (x + 1))).re ∂(Measure.pi fun _ ↦ ν)) =
      (∏ x : Fin L, exactSFFTransferMatrix t V W μ uOdd vOdd uEven vEven (p x) (p (x + 1))).re :=
    fun p ↦ by
      change (∫ ω : Fin L → Ω × Ω × Ω × Ω,
        Complex.reCLM (∏ x : Fin L, M (ω x) (p x) (p (x + 1))) ∂(Measure.pi fun _ ↦ ν)) = _
      rw [Complex.reCLM.integral_comp_comm (hint_prod p), Complex.reCLM_apply]
      congr 1
      rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin L ↦ ν)
        (fun x (y : Ω × Ω × Ω × Ω) ↦ M y (p x) (p (x + 1)))]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [exactSFFTransferMatrix, matrixExpectation_apply]
  simp_rw [hcomm, ← Complex.re_sum]
  congr 1
  have hpow : (exactSFFTransferMatrix t V W μ uOdd vOdd uEven vEven ^ L).trace =
      (List.ofFn fun _ : Fin L ↦
        exactSFFTransferMatrix t V W μ uOdd vOdd uEven vEven).prod.trace := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [hpow, trace_list_ofFn_prod]

private lemma conjMat_siteShift (n : ℕ) [NeZero n] :
    conjMat (siteShift n) = siteShift n := by
  ext σ τ
  simp only [conjMat_apply, siteShift_apply]
  split_ifs <;> simp

private lemma conjMat_siteShift_conjTranspose (n : ℕ) [NeZero n] :
    conjMat ((siteShift n)ᴴ) = (siteShift n)ᵀ := by
  ext σ τ
  simp only [conjMat_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, siteShift_apply]
  split_ifs <;> simp

private lemma evenBrickLayer_left_comm_right (t : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    evenBrickLayer (fun _ : Fin t ↦ A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B) =
      evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B) *
        evenBrickLayer (fun _ : Fin t ↦ A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [evenBrickLayer_mul, evenBrickLayer_mul]
  congr 1
  ext j p q
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma integrable_unitary_evenBrick_left {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hg : Measurable g)
    (hg_u : ∀ ω, g ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j) :
    Integrable (fun ω : Ω ↦
      (evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))))
        i j) μ := by
  have hm : Measurable (fun ω : Ω ↦
      (evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))))
        i j) := by
    simp only [Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def, evenBrickLayer_apply]
    refine Measurable.mul ?_ ((continuous_conj.measurable).comp ?_)
    · exact Finset.measurable_prod _ fun _ _ ↦
        (Matrix.measurable_apply.comp hg).mul measurable_const
    · exact Finset.measurable_prod _ fun _ _ ↦
        (Matrix.measurable_apply.comp hg).mul measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
  have h1 : ‖evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i.1 j.1‖ ≤ 1 :=
    evenBrickLayer_entry_norm_le_one
      (fun _ a b ↦ kronecker_left_one_entry_norm_le_one (hg_u ω) a b) i.1 j.1
  have h2 : ‖evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i.2 j.2‖ ≤ 1 :=
    evenBrickLayer_entry_norm_le_one
      (fun _ a b ↦ kronecker_left_one_entry_norm_le_one (hg_u ω) a b) i.2 j.2
  calc ‖evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i.1 j.1‖ *
        ‖evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i.2 j.2‖
      ≤ 1 * ‖evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i.2 j.2‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i.2 j.2‖ :=
        one_mul _
    _ ≤ 1 := h2

private lemma integrable_unitary_evenBrick_right {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hg : Measurable g)
    (hg_u : ∀ ω, g ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j) :
    Integrable (fun ω : Ω ↦
      (evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω)))
        i j) μ := by
  have hm : Measurable (fun ω : Ω ↦
      (evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω)))
        i j) := by
    simp only [Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def, evenBrickLayer_apply]
    refine Measurable.mul ?_ ((continuous_conj.measurable).comp ?_)
    · exact Finset.measurable_prod _ fun _ _ ↦
        measurable_const.mul (Matrix.measurable_apply.comp hg)
    · exact Finset.measurable_prod _ fun _ _ ↦
        measurable_const.mul (Matrix.measurable_apply.comp hg)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
  have h1 : ‖evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) i.1 j.1‖ ≤ 1 :=
    evenBrickLayer_entry_norm_le_one
      (fun _ a b ↦ kronecker_one_right_entry_norm_le_one (hg_u ω) a b) i.1 j.1
  have h2 : ‖evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) i.2 j.2‖ ≤ 1 :=
    evenBrickLayer_entry_norm_le_one
      (fun _ a b ↦ kronecker_one_right_entry_norm_le_one (hg_u ω) a b) i.2 j.2
  calc ‖evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) i.1 j.1‖ *
        ‖evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) i.2 j.2‖
      ≤ 1 * ‖evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) i.2 j.2‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) i.2 j.2‖ :=
        one_mul _
    _ ≤ 1 := h2

private lemma matrixExpectation_mul_const_right {Ω l m n : Type*} [MeasurableSpace Ω]
    [Fintype m] (μ : Measure Ω) (F : Ω → Matrix l m ℂ) (B : Matrix m n ℂ)
    (hF : ∀ i k, Integrable (fun ω ↦ F ω i k) μ) :
    matrixExpectation μ (fun ω ↦ F ω * B) = matrixExpectation μ F * B := by
  ext i j
  simp only [matrixExpectation_apply, Matrix.mul_apply]
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hF i k).mul_const (B k j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_mul_const (B k j) _

private lemma matrixExpectation_const_left_mul {Ω l m n : Type*} [MeasurableSpace Ω]
    [Fintype m] (μ : Measure Ω) (A : Matrix l m ℂ) (F : Ω → Matrix m n ℂ)
    (hF : ∀ k j, Integrable (fun ω ↦ F ω k j) μ) :
    matrixExpectation μ (fun ω ↦ A * F ω) = A * matrixExpectation μ F := by
  ext i j
  simp only [matrixExpectation_apply, Matrix.mul_apply]
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hF k j).const_mul (A i k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_const_mul (A i k) _

private lemma matrixExpectation_prod_mul {Ω₁ Ω₂ l m n : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype m]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    (F : Ω₁ → Matrix l m ℂ) (G : Ω₂ → Matrix m n ℂ)
    (hF : ∀ i k, Integrable (fun ω ↦ F ω i k) μ₁)
    (hG : ∀ k j, Integrable (fun ω ↦ G ω k j) μ₂) :
    matrixExpectation (μ₁.prod μ₂) (fun z ↦ F z.1 * G z.2) =
      matrixExpectation μ₁ F * matrixExpectation μ₂ G := by
  ext i j
  simp only [matrixExpectation_apply, Matrix.mul_apply]
  have hint : ∀ k, Integrable (fun z : Ω₁ × Ω₂ ↦ F z.1 i k * G z.2 k j) (μ₁.prod μ₂) :=
    fun k ↦ (hF i k).mul_prod (hG k j)
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact MeasureTheory.integral_prod_mul (fun ω₁ ↦ F ω₁ i k) (fun ω₂ ↦ G ω₂ k j)

private lemma matrixExpectation_conjTranspose {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix m n ℂ) (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) :
    (matrixExpectation μ F)ᴴ = matrixExpectation μ (fun ω ↦ (F ω)ᴴ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, matrixExpectation_apply, Complex.star_def]
  exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hF j i)).symm

private lemma matrixExpectation_comm {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F G : Ω → Matrix m m ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ)
    (hG : ∀ i j, Integrable (fun ω ↦ G ω i j) μ)
    (hcomm : ∀ ω₁ ω₂, F ω₁ * G ω₂ = G ω₂ * F ω₁) :
    matrixExpectation μ F * matrixExpectation μ G =
      matrixExpectation μ G * matrixExpectation μ F := by
  rw [← matrixExpectation_prod_mul μ μ F G hF hG, ← matrixExpectation_prod_mul μ μ G F hG hF]
  ext i j
  simp only [matrixExpectation_apply]
  have h1 : ∀ ω₁ ω₂, (F ω₁ * G ω₂) i j = (G ω₂ * F ω₁) i j := fun ω₁ ω₂ ↦ by rw [hcomm ω₁ ω₂]
  have hint : Integrable (fun z : Ω × Ω ↦ (F z.1 * G z.2) i j) (μ.prod μ) := by
    simp only [Matrix.mul_apply]
    exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hF i k).mul_prod (hG k j)
  have hint_uncurry :
      Integrable (Function.uncurry fun ω₁ ω₂ : Ω ↦ (G ω₂ * F ω₁) i j) (μ.prod μ) := by
    have hswap : (Function.uncurry fun ω₁ ω₂ : Ω ↦ (G ω₂ * F ω₁) i j) =
        fun z : Ω × Ω ↦ (F z.1 * G z.2) i j := by
      ext1 ⟨ω₁, ω₂⟩; exact (h1 ω₁ ω₂).symm
    rw [hswap]
    exact hint
  rw [MeasureTheory.integral_prod _ hint]
  simp_rw [h1]
  rw [MeasureTheory.integral_integral_swap hint_uncurry, MeasureTheory.integral_prod]
  simp only [Matrix.mul_apply]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hG i k).mul_prod (hF k j)

private lemma integrable_comp_of_map_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {f g : Ω → α} (hf : Measurable f) (hg : Measurable g)
    (hmap : Measure.map f μ = Measure.map g μ)
    {Φ : α → ℂ} (hΦ : Measurable Φ) (hint : Integrable (fun ω ↦ Φ (f ω)) μ) :
    Integrable (fun ω ↦ Φ (g ω)) μ := by
  have hm : AEStronglyMeasurable Φ (Measure.map f μ) := hΦ.aestronglyMeasurable
  have h1 : Integrable Φ (Measure.map f μ) := (integrable_map_measure hm hf.aemeasurable).mpr hint
  rw [hmap] at h1
  exact (integrable_map_measure hΦ.aestronglyMeasurable hg.aemeasurable).mp h1

private lemma matrixExpectation_map_eq {Ω m n p q : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → Matrix m n ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hmap : Measure.map f μ = Measure.map g μ)
    {Φ : Matrix m n ℂ → Matrix p q ℂ} (hΦ : Measurable Φ) :
    matrixExpectation μ (fun ω ↦ Φ (f ω)) = matrixExpectation μ (fun ω ↦ Φ (g ω)) := by
  ext i j
  simp only [matrixExpectation_apply]
  have h1 : (∫ ω, (Φ (f ω)) i j ∂μ) = ∫ M, (Φ M) i j ∂(Measure.map f μ) := by
    refine (MeasureTheory.integral_map hf.aemeasurable
      (f := fun M : Matrix m n ℂ ↦ (Φ M) i j) ?_).symm
    exact (Matrix.measurable_apply.comp hΦ).aestronglyMeasurable
  have h2 : (∫ ω, (Φ (g ω)) i j ∂μ) = ∫ M, (Φ M) i j ∂(Measure.map g μ) := by
    refine (MeasureTheory.integral_map hg.aemeasurable
      (f := fun M : Matrix m n ℂ ↦ (Φ M) i j) ?_).symm
    exact (Matrix.measurable_apply.comp hΦ).aestronglyMeasurable
  rw [h1, hmap, h2]

private lemma integrable_mul_left_prod {Ω₁ Ω₂ m : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype m]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (F : Ω₁ → Matrix m m ℂ) (G : Ω₂ → Matrix m m ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ₁)
    (hG : ∀ i j, Integrable (fun ω ↦ G ω i j) μ₂) :
    ∀ i j, Integrable (fun z : Ω₁ × Ω₂ ↦ (F z.1 * G z.2) i j) (μ₁.prod μ₂) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hF i k).mul_prod (hG k j)

private lemma integrable_mul_const_right {Ω l m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (F : Ω → Matrix l m ℂ) (B : Matrix m l ℂ)
    (hF : ∀ i k, Integrable (fun ω ↦ F ω i k) μ) (i j) :
    Integrable (fun ω ↦ (F ω * B) i j) μ := by
  simp only [Matrix.mul_apply]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hF i k).mul_const _

private lemma trace_mul_pow_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (L : ℕ) [NeZero L] :
    ((A * B) ^ L).trace = ((B * A) ^ L).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hmul : ∀ n : ℕ, (A * B) ^ (n + 1) = A * ((B * A) ^ n * B) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc (A * B) ^ (n + 1 + 1)
          = (A * B) ^ (n + 1) * (A * B) := pow_succ _ (n + 1)
        _ = (A * ((B * A) ^ n * B)) * (A * B) := by rw [ih]
        _ = A * ((B * A) ^ (n + 1) * B) := by
            rw [pow_succ]; simp only [Matrix.mul_assoc]
  rw [hmul k, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, ← pow_succ]

private lemma measurable_kron_conj_evenBrick_left (t : ℕ) :
    Measurable (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦
      evenBrickLayer (fun _ : Fin t ↦ X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def, evenBrickLayer_apply]
  refine Measurable.mul ?_ ((continuous_conj.measurable).comp ?_)
  · exact Finset.measurable_prod _ fun _ _ ↦ (Matrix.measurable_apply).mul measurable_const
  · exact Finset.measurable_prod _ fun _ _ ↦ (Matrix.measurable_apply).mul measurable_const

private lemma measurable_kron_conj_evenBrick_right (t : ℕ) :
    Measurable (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦
      evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ X) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ X))) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def, evenBrickLayer_apply]
  refine Measurable.mul ?_ ((continuous_conj.measurable).comp ?_)
  · exact Finset.measurable_prod _ fun _ _ ↦ measurable_const.mul (Matrix.measurable_apply)
  · exact Finset.measurable_prod _ fun _ _ ↦ measurable_const.mul (Matrix.measurable_apply)

private lemma measurable_transpose :
    Measurable (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ Xᵀ) :=
  Matrix.measurable_iff.mpr fun i j ↦ Matrix.measurable_apply (i := j) (j := i)

private lemma measurable_conjTranspose :
    Measurable (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ Xᴴ) :=
  Matrix.measurable_iff.mpr fun i j ↦
    continuous_star.measurable.comp (Matrix.measurable_apply (i := j) (j := i))

private lemma kronecker_conj_conjTranspose {ι : Type*} (M : Matrix ι ι ℂ) :
    (M ⊗ₖ conjMat M)ᴴ = Mᴴ ⊗ₖ conjMat (Mᴴ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.conjTranspose_apply, star_mul, mul_comm]

private lemma evenBrickLayer_left_conjTranspose (t : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (evenBrickLayer (fun _ : Fin t ↦ X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))ᴴ =
      evenBrickLayer (fun _ : Fin t ↦ Xᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [evenBrickLayer_conjTranspose]
  congr 1
  ext _ ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm, apply_ite star]

private lemma evenBrickLayer_right_conjTranspose (t : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ X))ᴴ =
      evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Xᴴ) := by
  rw [evenBrickLayer_conjTranspose]
  congr 1
  ext _ ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm, apply_ite star]

private noncomputable def kronConj {ι : Type*} (M : Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  M ⊗ₖ conjMat M

private lemma kronConj_def {ι : Type*} (M : Matrix ι ι ℂ) :
    kronConj M = M ⊗ₖ conjMat M := by rfl

private lemma kronConj_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    kronConj (A * B) = kronConj A * kronConj B := by
  dsimp only [kronConj]; rw [conjMat_mul, ← Matrix.mul_kronecker_mul]

private lemma kronConj_conjTranspose {ι : Type*} (M : Matrix ι ι ℂ) :
    (kronConj M)ᴴ = kronConj (Mᴴ) := by
  dsimp only [kronConj]; exact kronecker_conj_conjTranspose M

private noncomputable def evenBrickLeft (t : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
  evenBrickLayer (fun _ : Fin t ↦ X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

private noncomputable def evenBrickRight (t : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
  evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ X)

private noncomputable def kronEvenLeft (t : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
  kronConj (evenBrickLeft t X)

private noncomputable def kronEvenRight (t : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
  kronConj (evenBrickRight t X)

private lemma measurable_kronEvenLeft (t : ℕ) : Measurable (kronEvenLeft t) := by
  unfold kronEvenLeft kronConj evenBrickLeft
  exact measurable_kron_conj_evenBrick_left t

private lemma measurable_kronEvenRight (t : ℕ) : Measurable (kronEvenRight t) := by
  unfold kronEvenRight kronConj evenBrickRight
  exact measurable_kron_conj_evenBrick_right t

private lemma integrable_kronEvenLeft {Ω : Type*} [MeasurableSpace Ω] (t : ℕ) (μ : Measure Ω)
    [IsFiniteMeasure μ] (g : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hg : Measurable g)
    (hg_u : ∀ ω, g ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j) :
    Integrable (fun ω ↦ kronEvenLeft t (g ω) i j) μ := by
  simpa only [kronEvenLeft, kronConj, evenBrickLeft] using
    integrable_unitary_evenBrick_left t μ g hg hg_u i j

private lemma integrable_kronEvenRight {Ω : Type*} [MeasurableSpace Ω] (t : ℕ) (μ : Measure Ω)
    [IsFiniteMeasure μ] (g : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hg : Measurable g)
    (hg_u : ∀ ω, g ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j) :
    Integrable (fun ω ↦ kronEvenRight t (g ω) i j) μ := by
  simpa only [kronEvenRight, kronConj, evenBrickRight] using
    integrable_unitary_evenBrick_right t μ g hg hg_u i j

private lemma kronEvenLeft_conjTranspose (t : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronEvenLeft t X)ᴴ = kronEvenLeft t (Xᴴ) := by
  dsimp only [kronEvenLeft, evenBrickLeft]
  rw [kronConj_conjTranspose, evenBrickLayer_left_conjTranspose]

private lemma kronEvenRight_conjTranspose (t : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronEvenRight t X)ᴴ = kronEvenRight t (Xᴴ) := by
  dsimp only [kronEvenRight, evenBrickRight]
  rw [kronConj_conjTranspose, evenBrickLayer_right_conjTranspose]

private lemma kronEvenLeft_comm_right (t : ℕ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    kronEvenLeft t X * kronEvenRight t Y = kronEvenRight t Y * kronEvenLeft t X := by
  dsimp only [kronEvenLeft, kronEvenRight, evenBrickLeft, evenBrickRight]
  rw [← kronConj_mul, ← kronConj_mul, evenBrickLayer_left_comm_right]

private lemma exactSFFTransferMatrix_factor
    {Ω : Type*} [MeasurableSpace Ω] (t : ℕ) [NeZero t]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (uOdd vOdd uEven vEven : Ω → Matrix (Fin 2) (Fin 2) ℂ)
    (huO : Measurable uOdd) (hvO : Measurable vOdd)
    (huE : Measurable uEven) (hvE : Measurable vEven)
    (huO_u : ∀ ω, uOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvO_u : ∀ ω, vOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (huE_u : ∀ ω, uEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvE_u : ∀ ω, vEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    exactSFFTransferMatrix t V W μ uOdd vOdd uEven vEven =
      matrixExpectation μ (fun ω ↦ kronEvenLeft t (uOdd ω)ᵀ) *
        (kronConj (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V)) *
          matrixExpectation μ (fun ω ↦ kronEvenLeft t (vOdd ω)) *
          kronConj (siteShift (2 * t)) *
          matrixExpectation μ (fun ω ↦ kronEvenLeft t (uEven ω)ᵀ) *
          kronConj (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W)) *
          matrixExpectation μ (fun ω ↦ kronEvenLeft t (vEven ω)) *
          kronConj ((siteShift (2 * t))ᴴ)) := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  let A := matrixExpectation μ (fun ω ↦ kronEvenLeft t (uOdd ω)ᵀ)
  let B := matrixExpectation μ (fun ω ↦ kronEvenLeft t (vOdd ω))
  let C := matrixExpectation μ (fun ω ↦ kronEvenLeft t (uEven ω)ᵀ)
  let D := matrixExpectation μ (fun ω ↦ kronEvenLeft t (vEven ω))
  let KV := kronConj (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V))
  let KW := kronConj (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W))
  let KS := kronConj (siteShift (2 * t))
  let KSH := kronConj ((siteShift (2 * t))ᴴ)
  have hiA := integrable_kronEvenLeft t μ (fun ω ↦ (uOdd ω)ᵀ) (measurable_transpose.comp huO)
    (fun ω ↦ transpose_mem_unitaryGroup (huO_u ω))
  have hiB := integrable_kronEvenLeft t μ vOdd hvO hvO_u
  have hiC := integrable_kronEvenLeft t μ (fun ω ↦ (uEven ω)ᵀ) (measurable_transpose.comp huE)
    (fun ω ↦ transpose_mem_unitaryGroup (huE_u ω))
  have hiD := integrable_kronEvenLeft t μ vEven hvE hvE_u
  have hfun :
      (fun ω : Ω × Ω × Ω × Ω ↦
        cellForwardTransfer V W (uOdd ω.1) (vOdd ω.2.1) (uEven ω.2.2.1) (vEven ω.2.2.2) t ⊗ₖ
          conjMat (cellForwardTransfer V W (uOdd ω.1) (vOdd ω.2.1)
            (uEven ω.2.2.1) (vEven ω.2.2.2) t)) =
      fun ω ↦
        (kronEvenLeft t (uOdd ω.1)ᵀ * KV) *
          ((kronEvenLeft t (vOdd ω.2.1) * KS) *
            ((kronEvenLeft t (uEven ω.2.2.1)ᵀ * KW) *
              (kronEvenLeft t (vEven ω.2.2.2) * KSH))) := by
    ext1 ⟨ω₁, ω₂, ω₃, ω₄⟩
    change kronConj (cellForwardTransfer V W (uOdd ω₁) (vOdd ω₂) (uEven ω₃) (vEven ω₄) t) = _
    rw [cellForwardTransfer_def]
    simp only [kronConj_mul, Matrix.mul_assoc]
    rfl
  rw [exactSFFTransferMatrix, hfun]
  have h4 : matrixExpectation μ (fun ω ↦ kronEvenLeft t (vEven ω) * KSH) = D * KSH :=
    matrixExpectation_mul_const_right μ _ _ hiD
  have hi4 := integrable_mul_const_right _ KSH hiD
  have h3c : matrixExpectation μ (fun ω ↦ kronEvenLeft t (uEven ω)ᵀ * KW) = C * KW :=
    matrixExpectation_mul_const_right μ _ _ hiC
  have hi3c := integrable_mul_const_right _ KW hiC
  have h34 :
      matrixExpectation (μ.prod μ) (fun z : Ω × Ω ↦
        (kronEvenLeft t (uEven z.1)ᵀ * KW) * (kronEvenLeft t (vEven z.2) * KSH)) =
        (C * KW) * (D * KSH) := by
    rw [matrixExpectation_prod_mul μ μ _ _ hi3c hi4, h3c, h4]
  have hi34 := integrable_mul_left_prod _ _ hi3c hi4
  have h2c : matrixExpectation μ (fun ω ↦ kronEvenLeft t (vOdd ω) * KS) = B * KS :=
    matrixExpectation_mul_const_right μ _ _ hiB
  have hi2c := integrable_mul_const_right _ KS hiB
  have h234 :
      matrixExpectation (μ.prod (μ.prod μ)) (fun z : Ω × Ω × Ω ↦
        (kronEvenLeft t (vOdd z.1) * KS) *
          ((kronEvenLeft t (uEven z.2.1)ᵀ * KW) *
            (kronEvenLeft t (vEven z.2.2) * KSH))) =
        (B * KS) * ((C * KW) * (D * KSH)) := by
    rw [matrixExpectation_prod_mul μ (μ.prod μ) _ _ hi2c hi34, h2c, h34]
  have hi234 := integrable_mul_left_prod _ _ hi2c hi34
  have h1c : matrixExpectation μ (fun ω ↦ kronEvenLeft t (uOdd ω)ᵀ * KV) = A * KV :=
    matrixExpectation_mul_const_right μ _ _ hiA
  have hi1c := integrable_mul_const_right _ KV hiA
  rw [matrixExpectation_prod_mul μ (μ.prod (μ.prod μ)) _ _ hi1c hi234, h1c, h234]
  simp only [Matrix.mul_assoc]
  rfl

/-- Left/right `OL`-commutation factorization relating `exactSFFTransferMatrix` and
`sffTransferMatrix` for a fixed `(V, W)` cell without taking `L`-power traces:
`exactSFFTransferMatrix = OL * N` and `sffTransferMatrix = N * OL`, where `OL` acts only on
left qubits via `u` and fixes all double-momentum states `unitDoubleMomentumState t ν`. -/
theorem exists_exactSFFTransferMatrix_sffTransferMatrix_comm_factor
    {Ω : Type*} [MeasurableSpace Ω] (t : ℕ) [NeZero t]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (uOdd vOdd uEven vEven u v : Ω → Matrix (Fin 2) (Fin 2) ℂ)
    (huO : Measurable uOdd) (hvO : Measurable vOdd)
    (huE : Measurable uEven) (hvE : Measurable vEven)
    (hu : Measurable u) (hv : Measurable v)
    (huO_u : ∀ ω, uOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvO_u : ∀ ω, vOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (huE_u : ∀ ω, uEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvE_u : ∀ ω, vEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hmap1 : Measure.map (fun ω ↦ (uOdd ω)ᵀ) μ = Measure.map u μ)
    (hmap2 : Measure.map vOdd μ = Measure.map (fun ω ↦ (u ω)ᴴ) μ)
    (hmap3 : Measure.map (fun ω ↦ (uEven ω)ᵀ) μ = Measure.map (fun ω ↦ (v ω)ᴴ) μ)
    (hmap4 : Measure.map vEven μ = Measure.map v μ) :
    let OL := matrixExpectation μ fun ω ↦
      evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    ∃ N : Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
        ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ,
      exactSFFTransferMatrix t V W μ uOdd vOdd uEven vEven = OL * N ∧
        sffTransferMatrix t V W μ u v = N * OL := by
  intro OL
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  let KV := kronConj (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V))
  let KW := kronConj (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W))
  let KS := kronConj (siteShift (2 * t))
  let KSH := kronConj ((siteShift (2 * t))ᴴ)
  let A := matrixExpectation μ (fun ω ↦ kronEvenLeft t (uOdd ω)ᵀ)
  let B := matrixExpectation μ (fun ω ↦ kronEvenLeft t (vOdd ω))
  let C := matrixExpectation μ (fun ω ↦ kronEvenLeft t (uEven ω)ᵀ)
  let D := matrixExpectation μ (fun ω ↦ kronEvenLeft t (vEven ω))
  let C' := matrixExpectation μ (fun ω ↦ kronEvenRight t (uEven ω)ᵀ)
  let D' := matrixExpectation μ (fun ω ↦ kronEvenRight t (vEven ω))
  have hiA := integrable_kronEvenLeft t μ (fun ω ↦ (uOdd ω)ᵀ) (measurable_transpose.comp huO)
    (fun ω ↦ transpose_mem_unitaryGroup (huO_u ω))
  have hiC := integrable_kronEvenLeft t μ (fun ω ↦ (uEven ω)ᵀ) (measurable_transpose.comp huE)
    (fun ω ↦ transpose_mem_unitaryGroup (huE_u ω))
  have hiD := integrable_kronEvenLeft t μ vEven hvE hvE_u
  have hiC' := integrable_kronEvenRight t μ (fun ω ↦ (uEven ω)ᵀ) (measurable_transpose.comp huE)
    (fun ω ↦ transpose_mem_unitaryGroup (huE_u ω))
  have hiD' := integrable_kronEvenRight t μ vEven hvE hvE_u
  have hSC : KS * C = C' * KS := by
    dsimp only [C, C', KS]
    rw [← matrixExpectation_const_left_mul μ (kronConj (siteShift (2 * t))) _ hiC,
      ← matrixExpectation_mul_const_right μ _ (kronConj (siteShift (2 * t))) hiC']
    congr 1; ext1 ω
    dsimp only [kronEvenLeft, kronEvenRight, evenBrickLeft, evenBrickRight]
    rw [← kronConj_mul, ← kronConj_mul, siteShift_mul_evenBrickLayer_left_eq_right]
  have hDS : D * KSH = KSH * D' := by
    dsimp only [D, D', KSH]
    rw [← matrixExpectation_mul_const_right μ _ (kronConj (siteShift (2 * t))ᴴ) hiD,
      ← matrixExpectation_const_left_mul μ (kronConj (siteShift (2 * t))ᴴ) _ hiD']
    congr 1; ext1 ω
    dsimp only [kronEvenLeft, kronEvenRight, evenBrickLeft, evenBrickRight]
    rw [← kronConj_mul, ← kronConj_mul, evenBrickLayer_left_mul_siteShift_conjTranspose]
  let OLk := matrixExpectation μ (fun ω ↦ kronEvenLeft t (u ω))
  let ORk := matrixExpectation μ (fun ω ↦ kronEvenRight t (v ω))
  have hOLk : OLk = OL := by
    dsimp only [OL, OLk, kronEvenLeft, kronConj, evenBrickLeft]
  have hA_eq : A = OLk :=
    matrixExpectation_map_eq (measurable_transpose.comp huO) hu hmap1 (measurable_kronEvenLeft t)
  have hD'_eq : D' = ORk :=
    matrixExpectation_map_eq hvE hv hmap4 (measurable_kronEvenRight t)
  have hiu : ∀ i j, Integrable (fun ω ↦ kronEvenLeft t (u ω) i j) μ := fun i j ↦
    integrable_comp_of_map_eq (measurable_transpose.comp huO) hu hmap1
      (Matrix.measurable_apply.comp (measurable_kronEvenLeft t)) (hiA i j)
  have hiv : ∀ i j, Integrable (fun ω ↦ kronEvenRight t (v ω) i j) μ := fun i j ↦
    integrable_comp_of_map_eq hvE hv hmap4
      (Matrix.measurable_apply.comp (measurable_kronEvenRight t)) (hiD' i j)
  have hB_eq : B = OLkᴴ := by
    have hmap : matrixExpectation μ (fun ω ↦ kronEvenLeft t (vOdd ω)) =
        matrixExpectation μ (fun ω ↦ kronEvenLeft t ((fun X ↦ Xᴴ) (u ω))) :=
      matrixExpectation_map_eq hvO (measurable_conjTranspose.comp hu) hmap2
        (measurable_kronEvenLeft t)
    have hconj : OLkᴴ = matrixExpectation μ (fun ω ↦ kronEvenLeft t ((u ω)ᴴ)) := by
      rw [matrixExpectation_conjTranspose μ _ hiu]
      congr 1; ext1 ω
      exact kronEvenLeft_conjTranspose t (u ω)
    exact hmap.trans hconj.symm
  have hC'_eq : C' = ORkᴴ := by
    have hmap : matrixExpectation μ (fun ω ↦ kronEvenRight t ((uEven ω)ᵀ)) =
        matrixExpectation μ (fun ω ↦ kronEvenRight t ((fun X ↦ Xᴴ) (v ω))) :=
      matrixExpectation_map_eq (measurable_transpose.comp huE)
        (measurable_conjTranspose.comp hv) hmap3 (measurable_kronEvenRight t)
    have hconj : ORkᴴ = matrixExpectation μ (fun ω ↦ kronEvenRight t ((v ω)ᴴ)) := by
      rw [matrixExpectation_conjTranspose μ _ hiv]
      congr 1; ext1 ω
      exact kronEvenRight_conjTranspose t (v ω)
    exact hmap.trans hconj.symm
  have hOLOR : OLk * ORk = ORk * OLk :=
    matrixExpectation_comm μ _ _ hiu hiv fun ω₁ ω₂ ↦ kronEvenLeft_comm_right t (u ω₁) (v ω₂)
  have hOLH_ORH : OLkᴴ * ORkᴴ = ORkᴴ * OLkᴴ := by
    have := congrArg Matrix.conjTranspose hOLOR
    simpa [Matrix.conjTranspose_mul] using this.symm
  have hO : disorderChannel μ u v t = OLk * ORk := by
    simpa only [OLk, ORk, kronEvenLeft, kronEvenRight, kronConj, evenBrickLeft, evenBrickRight]
      using disorderChannel_def μ u v t
  have hKS_conj : KSH = (siteShift (2 * t))ᴴ ⊗ₖ (siteShift (2 * t))ᵀ := by
    dsimp only [KSH, kronConj]; rw [conjMat_siteShift_conjTranspose]
  let N := KV * (ORkᴴ * OLkᴴ) * KS * KW * KSH * ORk
  refine ⟨N, ?_, ?_⟩
  · have hfac := exactSFFTransferMatrix_factor t V W μ uOdd vOdd uEven vEven
      huO hvO huE hvE huO_u hvO_u huE_u hvE_u
    dsimp only at hfac
    rw [hfac]
    change A * (KV * B * KS * C * KW * D * KSH) = OL * N
    have hmid : KV * B * KS * C * KW * D * KSH = N := by
      calc KV * B * KS * C * KW * D * KSH
          = KV * B * (KS * C) * KW * (D * KSH) := by simp only [Matrix.mul_assoc]
        _ = KV * OLkᴴ * (ORkᴴ * KS) * KW * (KSH * ORk) := by
            rw [hSC, hDS, hB_eq, hC'_eq, hD'_eq]
        _ = KV * (OLkᴴ * ORkᴴ) * KS * KW * KSH * ORk := by simp only [Matrix.mul_assoc]
        _ = KV * (ORkᴴ * OLkᴴ) * KS * KW * KSH * ORk := by rw [hOLH_ORH]
    rw [hA_eq, hOLk, hmid]
  · rw [sffTransferMatrix_def]
    dsimp only
    rw [hO, Matrix.conjTranspose_mul]
    have hKV : evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V)) = KV := rfl
    have hKW : evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W)) = KW := rfl
    have hKS : siteShift (2 * t) ⊗ₖ conjMat (siteShift (2 * t)) = KS := rfl
    rw [hKV, hKW, hKS, ← hKS_conj, hOLOR]
    calc KV * (ORkᴴ * OLkᴴ) * KS * KW * KSH * (ORk * OLk)
        = N * OLk := by simp only [N, Matrix.mul_assoc]
      _ = N * OL := by rw [hOLk]

/-- Transfer-matrix SFF identity (`eq:transfermat` & `eq:SFFTM2`): when the i.i.d. single-site
ensembles `(uOdd, vOdd, uEven, vEven)` match the `u`/`v` ensemble laws under transpose and
Hermitian conjugation (`uOddᵀ ~ u`, `vOdd ~ uᴴ`, `uEvenᵀ ~ vᴴ`, `vEven ~ v`), the spectral
form factor equals `Re(tr(sffTransferMatrix^L))`. -/
theorem spectralFormFactor_eq_sffTransferMatrix_trace_pow
    {Ω : Type*} [MeasurableSpace Ω] (t L : ℕ) [NeZero t] [NeZero L]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (uOdd vOdd uEven vEven u v : Ω → Matrix (Fin 2) (Fin 2) ℂ)
    (huO : Measurable uOdd) (hvO : Measurable vOdd)
    (huE : Measurable uEven) (hvE : Measurable vEven)
    (hu : Measurable u) (hv : Measurable v)
    (huO_u : ∀ ω, uOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvO_u : ∀ ω, vOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (huE_u : ∀ ω, uEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvE_u : ∀ ω, vEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hmap1 : Measure.map (fun ω ↦ (uOdd ω)ᵀ) μ = Measure.map u μ)
    (hmap2 : Measure.map vOdd μ = Measure.map (fun ω ↦ (u ω)ᴴ) μ)
    (hmap3 : Measure.map (fun ω ↦ (uEven ω)ᵀ) μ = Measure.map (fun ω ↦ (v ω)ᴴ) μ)
    (hmap4 : Measure.map vEven μ = Measure.map v μ) :
    spectralFormFactor t L V W μ uOdd vOdd uEven vEven =
      (((sffTransferMatrix t V W μ u v) ^ L).trace).re := by
  rw [spectralFormFactor_eq_exactSFFTransferMatrix_trace_pow t L V W μ uOdd vOdd uEven vEven
    huO hvO huE hvE huO_u hvO_u huE_u hvE_u]
  obtain ⟨N, hExact, hSff⟩ := exists_exactSFFTransferMatrix_sffTransferMatrix_comm_factor
    t V W μ uOdd vOdd uEven vEven u v huO hvO huE hvE hu hv huO_u hvO_u huE_u hvE_u
    hmap1 hmap2 hmap3 hmap4
  rw [hExact, hSff, trace_mul_pow_comm]

end Papers.arxiv_2402_19096
