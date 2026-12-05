module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali K. Srinivasan, "Eigenbasis for a
   weighted adjacency matrix associated with the projective geometry $B_q(n)$",
   arXiv:2407.17796, https://arxiv.org/abs/2407.17796. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17796.Counting
public import Papers.arxiv_2407_17796.InductiveOps
public import Papers.arxiv_2407_17796.CharPairs

/-!
# Explicit Recursive Eigenbasis of $\mathcal{A}_n$

Formalizes the remainder of Section 3 and parts (i)–(ii) of Theorem 1.3 of Srinivasan
(`arXiv:2407.17796v1`):

- Two-step eigenvector recursion (`adjOp_add_thetaOp_eigenvector`,
  `adjOp_sub_thetaOp_eigenvector`) lifting eigenvectors of $\mathcal{A}_n$ to
  $\mathbb{C}[B_q(n)] \oplus W(0) \subseteq \mathbb{C}[B_q(n + 1)]$.
- Recursive definition of the canonical eigenbasis $\{v_\alpha \mid \alpha \in
  \mathcal{E}_q(n)\}$ (`eigenVec`), together with explicit base-case formulas for $n = 0, 1$.
- Eigenvalue property (`adjOp_eigenVec`) and basis property (`linearIndependent_eigenVec`,
  `span_eigenVec`, `basis_eigenVec`).

## Main declarations

- `adjOp_add_thetaOp_eigenvector`, `adjOp_sub_thetaOp_eigenvector`: eigenvector lifting formulas.
- `eigenVec`: inductively defined family of eigenvectors $v_\alpha$ indexed by
  $\alpha \in \mathcal{E}_q(n)$.
- `adjOp_eigenVec`, `linearIndependent_eigenVec`, `span_eigenVec`, `basis_eigenVec`:
  eigenvalue and basis properties of $\{v_\alpha \mid \alpha \in \mathcal{E}_q(n)\}$.

## Source correspondence

Source: `main.tex` (`arXiv:2407.17796v1`), Sections 1 and 3:
- Lemma 3.3 (`\label{kc}`, lines 921–969): `adjOp_add_thetaOp_eigenvector`,
  `adjOp_sub_thetaOp_eigenvector`.
- Eqs.,, (lines 974–1000): `eigenVec`.
- Theorem 1.3 (`\label{mt}`, lines 270–281, 972–1070): `adjOp_eigenVec`,
  `linearIndependent_eigenVec`, `span_eigenVec`, `basis_eigenVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators Papers.arxiv_2407_17796

section TwoStepEigenvector

variable (F : Type*) [Field F] [Fintype F]

private lemma eigenval_lift_zero_real {q : ℝ} (hq : q ≠ 1) (φ : ℝ) {n k : ℕ} (hk : k ≤ n) :
    q ^ k * ((φ * q ^ (n - k) - q ^ k) / (q - 1)) + φ * q ^ n =
      ((φ * q ^ (n + 1 - k) - q ^ k) / (q - 1)) * q ^ k ∧
    q ^ k + q * ((φ * q ^ (n - k) - q ^ k) / (q - 1)) =
      (φ * q ^ (n + 1 - k) - q ^ k) / (q - 1) := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hpow1 : q ^ (n - k) * q ^ k = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hpow2 : q ^ (n + 1 - k) = q * q ^ (n - k) := by
    rw [Nat.sub_add_comm hk, pow_succ']
  refine ⟨?_, ?_⟩
  · calc q ^ k * ((φ * q ^ (n - k) - q ^ k) / (q - 1)) + φ * q ^ n
        = (φ * (q ^ (n - k) * q ^ k) - q ^ k * q ^ k + φ * q ^ n * (q - 1)) / (q - 1) := by
            field_simp
      _ = (φ * (q * q ^ n) - q ^ k * q ^ k) / (q - 1) := by rw [hpow1]; ring
      _ = (φ * (q * (q ^ (n - k) * q ^ k)) - q ^ k * q ^ k) / (q - 1) := by rw [hpow1]
      _ = ((φ * q ^ (n + 1 - k) - q ^ k) / (q - 1)) * q ^ k := by
            rw [hpow2]; field_simp
  · calc q ^ k + q * ((φ * q ^ (n - k) - q ^ k) / (q - 1))
        = (q ^ k * (q - 1) + q * (φ * q ^ (n - k) - q ^ k)) / (q - 1) := by field_simp
      _ = (φ * q ^ (n + 1 - k) - q ^ k) / (q - 1) := by rw [hpow2]; field_simp; ring

private lemma eigenval_lift_one_real {q : ℝ} (hq : q ≠ 1) (φ : ℝ) {n k : ℕ} (hk : k ≤ n) :
    φ * q ^ (n - k) * ((φ * q ^ (n - k) - q ^ k) / (q - 1)) - φ * q ^ n =
      ((φ * q ^ (n + 1 - (k + 1)) - q ^ (k + 1)) / (q - 1)) * (φ * q ^ (n - k)) ∧
    φ * q ^ (n - k) - q * ((φ * q ^ (n - k) - q ^ k) / (q - 1)) =
      -((φ * q ^ (n + 1 - (k + 1)) - q ^ (k + 1)) / (q - 1)) := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hpow1 : q ^ (n - k) * q ^ k = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [Nat.add_sub_add_right]
  refine ⟨?_, ?_⟩
  · calc φ * q ^ (n - k) * ((φ * q ^ (n - k) - q ^ k) / (q - 1)) - φ * q ^ n
        = (φ * q ^ (n - k) * (φ * q ^ (n - k) - q ^ k) -
            φ * (q ^ (n - k) * q ^ k) * (q - 1)) / (q - 1) := by
            rw [hpow1]; field_simp
      _ = ((φ * q ^ (n - k) - q ^ (k + 1)) / (q - 1)) * (φ * q ^ (n - k)) := by
            rw [pow_succ]; field_simp; ring
  · calc φ * q ^ (n - k) - q * ((φ * q ^ (n - k) - q ^ k) / (q - 1))
        = (φ * q ^ (n - k) * (q - 1) - q * (φ * q ^ (n - k) - q ^ k)) / (q - 1) := by field_simp
      _ = -((φ * q ^ (n - k) - q ^ (k + 1)) / (q - 1)) := by rw [pow_succ]; field_simp; ring

/-- First eigenvector lifting identity (Lemma 3.3, part 1): if $\mathcal{A}_n(v) =
\frac{\varphi q^{n-k} - q^k}{q-1} v$, then $q^k v + \theta_n(v)$ is an eigenvector of
$\mathcal{A}_{n+1}$ with eigenvalue $\frac{\varphi q^{n+1-k} - q^k}{q-1}$. -/
theorem adjOp_add_thetaOp_eigenvector {n k : ℕ} (hk : k ≤ n) (φ : ℝ)
    {v : Submodule F (Fin n → F) → ℂ}
    (hv : adjOp F n φ v = (eigenval F n φ k : ℂ) • v) :
    adjOp F (n + 1) φ
        ((((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • embedVecOp F n v + thetaOp F n v) =
      (eigenval F (n + 1) φ k : ℂ) •
        ((((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • embedVecOp F n v + thetaOp F n v) := by
  have hq : (Fintype.card F : ℝ) ≠ 1 :=
    ne_of_gt (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  obtain ⟨hc1, hc2⟩ := eigenval_lift_zero_real hq φ hk
  rw [map_add, map_smul, adjOp_embedVecOp, adjOp_thetaOp, hv]
  have hc1' : (((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) * (eigenval F n φ k : ℂ) +
      ((φ * (Fintype.card F : ℝ) ^ n : ℝ) : ℂ) =
      (eigenval F (n + 1) φ k : ℂ) * (((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) := by
    rw [eigenval_def, eigenval_def]
    exact_mod_cast hc1
  have hc2' : (((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) +
      ((Fintype.card F : ℝ) : ℂ) * (eigenval F n φ k : ℂ) =
      (eigenval F (n + 1) φ k : ℂ) := by
    rw [eigenval_def, eigenval_def]
    exact_mod_cast hc2
  calc (((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) •
          (embedVecOp F n ((eigenval F n φ k : ℂ) • v) + thetaOp F n v) +
        (((φ * (Fintype.card F : ℝ) ^ n : ℝ) : ℂ) • embedVecOp F n v +
          ((Fintype.card F : ℝ) : ℂ) • thetaOp F n ((eigenval F n φ k : ℂ) • v))
      = ((((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) * (eigenval F n φ k : ℂ) +
            ((φ * (Fintype.card F : ℝ) ^ n : ℝ) : ℂ)) • embedVecOp F n v +
          ((((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) +
            ((Fintype.card F : ℝ) : ℂ) * (eigenval F n φ k : ℂ)) • thetaOp F n v := by
          simp only [map_smul, smul_add, smul_smul, add_smul]
          abel
    _ = (eigenval F (n + 1) φ k : ℂ) •
          ((((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • embedVecOp F n v + thetaOp F n v) := by
          rw [hc1', hc2', smul_add, smul_smul]

/-- Second eigenvector lifting identity (Lemma 3.3, part 2): if $\mathcal{A}_n(v) =
\frac{\varphi q^{n-k} - q^k}{q-1} v$, then $\varphi q^{n-k} v - \theta_n(v)$ is an eigenvector
of $\mathcal{A}_{n+1}$ with eigenvalue $\frac{\varphi q^{n+1-(k+1)} - q^{k+1}}{q-1}$. -/
theorem adjOp_sub_thetaOp_eigenvector {n k : ℕ} (hk : k ≤ n) (φ : ℝ)
    {v : Submodule F (Fin n → F) → ℂ}
    (hv : adjOp F n φ v = (eigenval F n φ k : ℂ) • v) :
    adjOp F (n + 1) φ
        (((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) • embedVecOp F n v - thetaOp F n v) =
      (eigenval F (n + 1) φ (k + 1) : ℂ) •
        (((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) • embedVecOp F n v - thetaOp F n v) := by
  have hq : (Fintype.card F : ℝ) ≠ 1 :=
    ne_of_gt (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  obtain ⟨hc1, hc2⟩ := eigenval_lift_one_real hq φ hk
  rw [map_sub, map_smul, adjOp_embedVecOp, adjOp_thetaOp, hv]
  have hc1' : ((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) * (eigenval F n φ k : ℂ) -
      ((φ * (Fintype.card F : ℝ) ^ n : ℝ) : ℂ) =
      (eigenval F (n + 1) φ (k + 1) : ℂ) *
        ((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) := by
    rw [eigenval_def, eigenval_def]
    exact_mod_cast hc1
  have hc2' : ((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) -
      ((Fintype.card F : ℝ) : ℂ) * (eigenval F n φ k : ℂ) =
      -(eigenval F (n + 1) φ (k + 1) : ℂ) := by
    rw [eigenval_def, eigenval_def]
    exact_mod_cast hc2
  calc ((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) •
          (embedVecOp F n ((eigenval F n φ k : ℂ) • v) + thetaOp F n v) -
        (((φ * (Fintype.card F : ℝ) ^ n : ℝ) : ℂ) • embedVecOp F n v +
          ((Fintype.card F : ℝ) : ℂ) • thetaOp F n ((eigenval F n φ k : ℂ) • v))
      = (((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) * (eigenval F n φ k : ℂ) -
            ((φ * (Fintype.card F : ℝ) ^ n : ℝ) : ℂ)) • embedVecOp F n v +
          (((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) -
            ((Fintype.card F : ℝ) : ℂ) * (eigenval F n φ k : ℂ)) • thetaOp F n v := by
          simp only [map_smul, smul_add, smul_smul, sub_smul]
          abel
    _ = (eigenval F (n + 1) φ (k + 1) : ℂ) •
          (((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) • embedVecOp F n v - thetaOp F n v) := by
          rw [hc1', hc2', smul_sub, smul_smul, neg_smul, sub_eq_add_neg]

end TwoStepEigenvector

section EigenbasisDefAndEigenvalue

variable (F : Type*) [Field F] [Fintype F]

/-- The inductively defined eigenbasis vector $v_\alpha \in \mathbb{C}[B_q(n)]$ for
$\alpha \in \mathcal{E}_q(n)$. -/
noncomputable def eigenVec (φ : ℝ) : ∀ {n : ℕ}, EigenIndex F n → (Submodule F (Fin n → F) → ℂ)
  | _, .nil => stdVec F ⊥
  | n + 1, .zero β =>
      (((Fintype.card F : ℝ) ^ nonzeroCount β : ℝ) : ℂ) • embedVecOp F n (eigenVec φ β) +
        thetaOp F n (eigenVec φ β)
  | n + 1, .one β =>
      ((φ * (Fintype.card F : ℝ) ^ (n - nonzeroCount β) : ℝ) : ℂ) •
          embedVecOp F n (eigenVec φ β) -
        thetaOp F n (eigenVec φ β)
  | n + 2, .char β χ =>
      charSubspaceMap F χ
        (schubertVecEquiv F (uniqueHyperplaneOfChar F χ)
          (by simpa using (uniqueHyperplaneOfChar_spec F χ).1) (eigenVec φ β))

@[simp, grind =] lemma eigenVec_nil (φ : ℝ) :
    eigenVec F φ (.nil : EigenIndex F 0) = stdVec F ⊥ := rfl

lemma eigenVec_zero (φ : ℝ) {n : ℕ} (β : EigenIndex F n) :
    eigenVec F φ (.zero β) =
      (((Fintype.card F : ℝ) ^ nonzeroCount β : ℝ) : ℂ) • embedVecOp F n (eigenVec F φ β) +
        thetaOp F n (eigenVec F φ β) := rfl

lemma eigenVec_one (φ : ℝ) {n : ℕ} (β : EigenIndex F n) :
    eigenVec F φ (.one β) =
      ((φ * (Fintype.card F : ℝ) ^ (n - nonzeroCount β) : ℝ) : ℂ) •
          embedVecOp F n (eigenVec F φ β) -
        thetaOp F n (eigenVec F φ β) := rfl

lemma eigenVec_char (φ : ℝ) {n : ℕ} (β : EigenIndex F n) (χ : NontrivialChar F (n + 1)) :
    eigenVec F φ (.char β χ) =
      charSubspaceMap F χ
        (schubertVecEquiv F (uniqueHyperplaneOfChar F χ)
          (by simpa using (uniqueHyperplaneOfChar_spec F χ).1) (eigenVec F φ β)) := rfl

lemma eigenVec_zero_nil (φ : ℝ) :
    eigenVec F φ (.zero .nil : EigenIndex F 1) = stdVec F ⊥ + stdVec F ⊤ := by
  simp only [eigenVec, nonzeroCount_nil, pow_zero, Complex.ofReal_one, one_smul, embedVecOp_stdVec,
    thetaOp_stdVec]
  congr 1
  · congr 1
    exact Submodule.map_bot _
  · rw [Finset.sum_eq_single (⊤ : Submodule F (Fin 1 → F))]
    · intro Y hY hYtop
      exfalso
      apply hYtop
      have hmem := (mem_geomFilter F).mp hY
      have hYne : Y ≠ ⊥ := fun h ↦ hmem.1 (h ▸ bot_le)
      obtain ⟨x, hxY, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hYne
      have hx0' : x 0 ≠ 0 := fun h0 ↦ hx0 (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
      have hspan : Submodule.span F {x} = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_singleton hx0, Module.finrank_fin_fun])
      exact top_le_iff.mp (hspan ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxY))
    · intro hmem
      exfalso
      apply hmem
      rw [mem_geomFilter]
      refine ⟨fun hle ↦ ?_, ?_⟩
      · have h1 : (Pi.single 0 (1 : F) : Fin 1 → F) ∈ hyperplaneSubmodule F 0 :=
          hle Submodule.mem_top
        rw [mem_hyperplaneSubmodule_iff] at h1
        simp at h1
      · ext v
        refine ⟨fun _ ↦ (Submodule.mem_bot F).2 (funext fun i ↦ Fin.elim0 i), fun hv ↦ ?_⟩
        rw [(Submodule.mem_bot F).1 hv]
        exact Submodule.zero_mem _

lemma eigenVec_one_nil (φ : ℝ) :
    eigenVec F φ (.one .nil : EigenIndex F 1) = (φ : ℂ) • stdVec F ⊥ - stdVec F ⊤ := by
  have h0 := eigenVec_zero_nil F φ
  simp only [eigenVec, nonzeroCount_nil, pow_zero, Complex.ofReal_one, one_smul] at h0
  simp only [eigenVec, nonzeroCount_nil, Nat.sub_zero, pow_zero, mul_one]
  have h1 : embedVecOp F 0 (stdVec F (⊥ : Submodule F (Fin 0 → F))) =
      stdVec F (⊥ : Submodule F (Fin 1 → F)) := by
    rw [embedVecOp_stdVec]
    congr 1
    exact Submodule.map_bot _
  rw [h1] at h0 ⊢
  have h2 : thetaOp F 0 (stdVec F (⊥ : Submodule F (Fin 0 → F))) =
      stdVec F (⊤ : Submodule F (Fin 1 → F)) := add_left_cancel h0
  rw [h2]

/-- Part (i) of Theorem 1.3: every $v_\alpha$ ($\alpha \in \mathcal{E}_q(n)$) is an eigenvector of
$\mathcal{A}_n$ with eigenvalue $\frac{\varphi q^{n - N(\alpha)} - q^{N(\alpha)}}{q - 1}$. -/
theorem adjOp_eigenVec (φ : ℝ) {n : ℕ} (α : EigenIndex F n) :
    adjOp F n φ (eigenVec F φ α) =
      (eigenval F n φ (nonzeroCount α) : ℂ) • eigenVec F φ α := by
  induction α with
  | nil =>
    ext X
    have hX : X = ⊥ := Subsingleton.elim X ⊥
    subst hX
    dsimp only [eigenVec]
    rw [adjOp_stdVec, Finset.sum_eq_single (⊥ : Submodule F (Fin 0 → F))]
    · simp [eigenval_def, pow_zero]
    · intro Y _ hY; exact absurd (Subsingleton.elim Y ⊥) hY
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | @zero m β ih =>
    simpa [eigenVec, nonzeroCount_zero] using
      adjOp_add_thetaOp_eigenvector F (nonzeroCount_le β) φ ih
  | @one m β ih =>
    simpa [eigenVec, nonzeroCount_one] using
      adjOp_sub_thetaOp_eigenvector F (nonzeroCount_le β) φ ih
  | @char m β χ ih =>
    dsimp only [eigenVec]
    rw [charSubspaceMap_schubertVecEquiv_adjOp, map_smul, ih, map_smul, map_smul, map_smul,
      smul_smul]
    congr 1
    have hq : (Fintype.card F : ℝ) ≠ 1 :=
      ne_of_gt (Nat.one_lt_cast.mpr Fintype.one_lt_card)
    have hq1 : (Fintype.card F : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq
    have hk : nonzeroCount β ≤ m := nonzeroCount_le β
    have hpow : (Fintype.card F : ℝ) ^ (m + 2 - (nonzeroCount β + 1)) =
        (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (m - nonzeroCount β) := by
      have hsub : m + 2 - (nonzeroCount β + 1) = (m - nonzeroCount β) + 1 := by omega
      rw [hsub, pow_succ']
    have hreal : (Fintype.card F : ℝ) * eigenval F m φ (nonzeroCount β) =
        eigenval F (m + 2) φ (nonzeroCount (β.char χ)) := by
      rw [eigenval_def, eigenval_def, nonzeroCount_char, hpow, pow_succ']
      field_simp
    exact_mod_cast hreal

end EigenbasisDefAndEigenvalue

section BasisProperty

private lemma addChar_zero_eq_one {F : Type*} [Field F] (ψ : AddChar (Fin 0 → F) ℂ) : ψ = 1 := by
  ext v
  have hv : v = 0 := funext fun i ↦ Fin.elim0 i
  subst hv
  simpa using AddChar.map_zero_eq_one ψ

private lemma eigenIndex_zero_eq_nil {F : Type*} [Field F] (α : EigenIndex F 0) : α = .nil := by
  cases α
  rfl

variable (F : Type*) [Field F] [Fintype F]

private def eigenIndexSuccEquiv (n : ℕ) :
    EigenIndex F (n + 1) ≃
      (EigenIndex F n ⊕ EigenIndex F n) ⊕
        (Σ _ : NontrivialChar F n, EigenIndex F (n - 1)) where
  toFun α := by
    cases α with
    | zero β => exact Sum.inl (Sum.inl β)
    | one β => exact Sum.inl (Sum.inr β)
    | char β χ => exact Sum.inr ⟨χ, β⟩
  invFun s := by
    rcases s with (β | β) | ⟨χ, β⟩
    · exact .zero β
    · exact .one β
    · cases n with
      | zero => exact absurd (addChar_zero_eq_one χ.1) χ.2
      | succ m => exact .char β χ
  left_inv α := by
    cases α with
    | zero β => rfl
    | one β => rfl
    | char β χ => rfl
  right_inv s := by
    rcases s with (β | β) | ⟨χ, β⟩
    · rfl
    · rfl
    · cases n with
      | zero => exact absurd (addChar_zero_eq_one χ.1) χ.2
      | succ m => rfl

private lemma twoByTwo_comb_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) {x y : V}
    (h1 : a • x + b • y = 0) (h2 : c • x + d • y = 0) : x = 0 ∧ y = 0 := by
  have hx : (a * d - b * c) • x = 0 := by
    calc (a * d - b * c) • x
        = d • (a • x + b • y) - b • (c • x + d • y) := by
            simp only [smul_add, smul_smul]; module
      _ = 0 := by rw [h1, h2, smul_zero, smul_zero, sub_zero]
  have hy : (a * d - b * c) • y = 0 := by
    calc (a * d - b * c) • y
        = a • (c • x + d • y) - c • (a • x + b • y) := by
            simp only [smul_add, smul_smul]; module
      _ = 0 := by rw [h1, h2, smul_zero, smul_zero, sub_zero]
  exact ⟨(smul_eq_zero.mp hx).resolve_left hdet, (smul_eq_zero.mp hy).resolve_left hdet⟩

private lemma twoByTwo_mem_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (x y : V) :
    x ∈ Submodule.span ℂ ({a • x + b • y, c • x + d • y} : Set V) ∧
    y ∈ Submodule.span ℂ ({a • x + b • y, c • x + d • y} : Set V) := by
  let S := Submodule.span ℂ ({a • x + b • y, c • x + d • y} : Set V)
  have hu : a • x + b • y ∈ S := Submodule.subset_span (by simp)
  have hv : c • x + d • y ∈ S := Submodule.subset_span (by simp)
  refine ⟨?_, ?_⟩
  · have hcomb : (a * d - b * c) • x ∈ S := by
      have heq : (a * d - b * c) • x = d • (a • x + b • y) - b • (c • x + d • y) := by
        simp only [smul_add, smul_smul]; module
      rw [heq]
      exact S.sub_mem (S.smul_mem d hu) (S.smul_mem b hv)
    simpa [smul_smul, inv_mul_cancel₀ hdet] using S.smul_mem (a * d - b * c)⁻¹ hcomb
  · have hcomb : (a * d - b * c) • y ∈ S := by
      have heq : (a * d - b * c) • y = a • (c • x + d • y) - c • (a • x + b • y) := by
        simp only [smul_add, smul_smul]; module
      rw [heq]
      exact S.sub_mem (S.smul_mem a hv) (S.smul_mem c hu)
    simpa [smul_smul, inv_mul_cancel₀ hdet] using S.smul_mem (a * d - b * c)⁻¹ hcomb

private lemma twoByTwo_det_ne_zero {φ : ℝ} (hφ : 0 < φ) (n k : ℕ) :
    (((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) * (-1 : ℂ) -
      (1 : ℂ) * ((φ * (Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) ≠ 0 := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < (Fintype.card F : ℝ) ^ k + φ * (Fintype.card F : ℝ) ^ (n - k) := by positivity
  intro h0
  have hreal : (Fintype.card F : ℝ) ^ k * (-1) - 1 * (φ * (Fintype.card F : ℝ) ^ (n - k)) = 0 := by
    exact_mod_cast h0
  linarith

private lemma linearIndependent_and_span_eigenVec {φ : ℝ} (hφ : 0 < φ) :
    ∀ n : ℕ,
      LinearIndependent ℂ (eigenVec F φ (n := n)) ∧
        Submodule.span ℂ (Set.range (eigenVec F φ (n := n))) = ⊤ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro g hg α
        have hα : α = .nil := eigenIndex_zero_eq_nil α
        subst hα
        have h0 := congr_fun hg ⊥
        rw [Finset.sum_eq_single (.nil : EigenIndex F 0)] at h0
        · simpa [stdVec_apply_self] using h0
        · intro β _ hβ; exact absurd (eigenIndex_zero_eq_nil β) hβ
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [eq_top_iff]
        intro v _
        have hv : v = v ⊥ • eigenVec F φ (.nil : EigenIndex F 0) := by
          ext X
          have hX : X = ⊥ := Subsingleton.elim X ⊥
          subst hX
          simp [stdVec_apply_self]
        rw [hv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.nil, rfl⟩)
    | succ n =>
      obtain ⟨hli_n, hsp_n⟩ := ih n (Nat.lt_succ_self n)
      have hcomp_inj : Function.Injective
          (fun p : (Submodule F (Fin n → F) → ℂ) × (Submodule F (Fin n → F) → ℂ) ↦
            embedVecOp F n p.1 + thetaOp F n p.2) := by
        intro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ heq
        dsimp only at heq
        have hdisj : Disjoint (embedVecSubmodule F n) (isotypicSubmodule F n 1) :=
          Disjoint.mono_right (fun _ hw ↦ hw.1)
            (isCompl_embedVecSubmodule_partialVecSubmodule F n).disjoint
        have hu_mem : embedVecOp F n (u₁ - u₂) ∈ embedVecSubmodule F n :=
          (range_embedVecOp F n).1 ▸ (⟨u₁ - u₂, rfl⟩ : _ ∈ (embedVecOp F n).range)
        have hw_mem : thetaOp F n (w₂ - w₁) ∈ isotypicSubmodule F n 1 :=
          (range_thetaOp F n).1 ▸ (⟨w₂ - w₁, rfl⟩ : _ ∈ (thetaOp F n).range)
        have hdiff : embedVecOp F n (u₁ - u₂) = thetaOp F n (w₂ - w₁) := by
          rw [map_sub, map_sub]
          exact sub_eq_of_eq_add (by
            calc embedVecOp F n u₁ = embedVecOp F n u₁ + thetaOp F n w₁ - thetaOp F n w₁ := by abel
              _ = embedVecOp F n u₂ + thetaOp F n w₂ - thetaOp F n w₁ := by rw [heq]
              _ = thetaOp F n w₂ - thetaOp F n w₁ + embedVecOp F n u₂ := by abel)
        have h0 : embedVecOp F n (u₁ - u₂) = 0 :=
          Submodule.disjoint_def.mp hdisj _ hu_mem (hdiff ▸ hw_mem)
        have hu12 : u₁ = u₂ := sub_eq_zero.mp ((range_embedVecOp F n).2 (by simpa using h0))
        have hw21 : w₂ - w₁ = 0 := (range_thetaOp F n).2 (by simpa [h0] using hdiff.symm)
        have hw12 : w₁ = w₂ := (sub_eq_zero.mp hw21).symm
        exact Prod.ext hu12 hw12
      have hli_zero_one : LinearIndependent ℂ
          (fun s : EigenIndex F n ⊕ EigenIndex F n ↦ match s with
            | Sum.inl β => eigenVec F φ (.zero β)
            | Sum.inr β => eigenVec F φ (.one β)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at hg
        dsimp only at hg
        let u := ∑ β : EigenIndex F n,
          (g (Sum.inl β) * (((Fintype.card F : ℝ) ^ nonzeroCount β : ℝ) : ℂ) +
            g (Sum.inr β) * ((φ * (Fintype.card F : ℝ) ^ (n - nonzeroCount β) : ℝ) : ℂ)) •
          eigenVec F φ β
        let w := ∑ β : EigenIndex F n, (g (Sum.inl β) - g (Sum.inr β)) • eigenVec F φ β
        have hsum_eq : embedVecOp F n u + thetaOp F n w = 0 := by
          simp only [u, w, map_sum, map_smul, ← Finset.sum_add_distrib]
          refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans hg
          dsimp [eigenVec]
          push_cast
          module
        have h0_pair : (0 : Submodule F (Fin (n + 1) → F) → ℂ) =
            embedVecOp F n 0 + thetaOp F n 0 := by simp
        have huw0 := hcomp_inj (a₁ := (u, w)) (a₂ := (0, 0)) (hsum_eq.trans h0_pair)
        have hu0 : u = 0 := congr_arg Prod.fst huw0
        have hw0 : w = 0 := congr_arg Prod.snd huw0
        have hcoeff_u := Fintype.linearIndependent_iff.mp hli_n _ hu0
        have hcoeff_w := Fintype.linearIndependent_iff.mp hli_n _ hw0
        intro s
        rcases s with β | β
        · have hdet := twoByTwo_det_ne_zero F hφ n (nonzeroCount β)
          exact (twoByTwo_comb_eq_zero
            (a := (((Fintype.card F : ℝ) ^ nonzeroCount β : ℝ) : ℂ))
            (b := ((φ * (Fintype.card F : ℝ) ^ (n - nonzeroCount β) : ℝ) : ℂ))
            (c := 1) (d := -1) (by simpa only [one_mul, mul_one] using hdet)
            (by simpa [smul_eq_mul, mul_comm] using hcoeff_u β)
            (by simpa [smul_eq_mul, sub_eq_add_neg] using hcoeff_w β)).1
        · have hdet := twoByTwo_det_ne_zero F hφ n (nonzeroCount β)
          exact (twoByTwo_comb_eq_zero
            (a := (((Fintype.card F : ℝ) ^ nonzeroCount β : ℝ) : ℂ))
            (b := ((φ * (Fintype.card F : ℝ) ^ (n - nonzeroCount β) : ℝ) : ℂ))
            (c := 1) (d := -1) (by simpa only [one_mul, mul_one] using hdet)
            (by simpa [smul_eq_mul, mul_comm] using hcoeff_u β)
            (by simpa [smul_eq_mul, sub_eq_add_neg] using hcoeff_w β)).2
      have hsp_zero_one : Submodule.span ℂ (Set.range
          (fun s : EigenIndex F n ⊕ EigenIndex F n ↦ match s with
            | Sum.inl β => eigenVec F φ (.zero β)
            | Sum.inr β => eigenVec F φ (.one β))) =
          embedVecSubmodule F n ⊔ isotypicSubmodule F n 1 := by
        let R := Submodule.span ℂ (Set.range
          (fun s : EigenIndex F n ⊕ EigenIndex F n ↦ match s with
            | Sum.inl β => eigenVec F φ (.zero β)
            | Sum.inr β => eigenVec F φ (.one β)))
        refine le_antisymm ?_ ?_
        · rw [Submodule.span_le]
          rintro _ ⟨β | β, rfl⟩
          · dsimp [eigenVec]
            exact Submodule.add_mem_sup
              (Submodule.smul_mem _ _
                ((range_embedVecOp F n).1 ▸ (⟨_, rfl⟩ : _ ∈ (embedVecOp F n).range)))
              ((range_thetaOp F n).1 ▸ (⟨_, rfl⟩ : _ ∈ (thetaOp F n).range))
          · dsimp [eigenVec]
            exact Submodule.sub_mem_sup
              (Submodule.smul_mem _ _
                ((range_embedVecOp F n).1 ▸ (⟨_, rfl⟩ : _ ∈ (embedVecOp F n).range)))
              ((range_thetaOp F n).1 ▸ (⟨_, rfl⟩ : _ ∈ (thetaOp F n).range))
        · have hpair : ∀ β : EigenIndex F n,
              embedVecOp F n (eigenVec F φ β) ∈ R ∧ thetaOp F n (eigenVec F φ β) ∈ R := by
            intro β
            have h2 := twoByTwo_mem_span (twoByTwo_det_ne_zero F hφ n (nonzeroCount β))
              (embedVecOp F n (eigenVec F φ β)) (thetaOp F n (eigenVec F φ β))
            have hsub : Submodule.span ℂ ({eigenVec F φ (.zero β), eigenVec F φ (.one β)} :
                Set (Submodule F (Fin (n + 1) → F) → ℂ)) ≤ R := by
              rw [Submodule.span_le]
              rintro _ (rfl | rfl)
              · exact Submodule.subset_span ⟨Sum.inl β, rfl⟩
              · exact Submodule.subset_span ⟨Sum.inr β, rfl⟩
            refine ⟨hsub ?_, hsub ?_⟩
            · simpa [eigenVec, sub_eq_add_neg] using h2.1
            · simpa [eigenVec, sub_eq_add_neg] using h2.2
          rw [← (range_embedVecOp F n).1, ← (range_thetaOp F n).1,
            ← Submodule.map_top (embedVecOp F n), ← Submodule.map_top (thetaOp F n), ← hsp_n,
            Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
          exact sup_le (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact (hpair β).1))
            (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact (hpair β).2))
      let charVec : ∀ (χ : NontrivialChar F n), EigenIndex F (n - 1) →
          (Submodule F (Fin (n + 1) → F) → ℂ) :=
        match n with
        | 0 => fun χ _ ↦ absurd (addChar_zero_eq_one χ.1) χ.2
        | m + 1 => fun χ β ↦ eigenVec F φ (.char β χ)
      have hli_char : ∀ χ : NontrivialChar F n, LinearIndependent ℂ (charVec χ) := by
        intro χ
        cases n with
        | zero => exact absurd (addChar_zero_eq_one χ.1) χ.2
        | succ m =>
          obtain ⟨hli_m, _⟩ := ih m (by omega)
          let hk : Module.finrank F (uniqueHyperplaneOfChar F χ) = m := by
            simpa using (uniqueHyperplaneOfChar_spec F χ).1
          let f : (Submodule F (Fin m → F) → ℂ) →ₗ[ℂ]
              (Submodule F (Fin (m + 2) → F) → ℂ) :=
            { toFun := fun v ↦
                charSubspaceMap F χ (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk v)
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          have hinj : Function.Injective f :=
            (range_charSubspaceMap F χ).2.comp (schubertVecEquiv F _ hk).injective
          exact LinearIndependent.map' hli_m f (LinearMap.ker_eq_bot.mpr hinj)
      have hsp_char : ∀ χ : NontrivialChar F n,
          Submodule.span ℂ (Set.range (charVec χ)) = isotypicSubmodule F n χ.1 := by
        intro χ
        cases n with
        | zero => exact absurd (addChar_zero_eq_one χ.1) χ.2
        | succ m =>
          obtain ⟨_, hsp_m⟩ := ih m (by omega)
          let hk : Module.finrank F (uniqueHyperplaneOfChar F χ) = m := by
            simpa using (uniqueHyperplaneOfChar_spec F χ).1
          let f : (Submodule F (Fin m → F) → ℂ) →ₗ[ℂ]
              (Submodule F (Fin (m + 2) → F) → ℂ) :=
            { toFun := fun v ↦
                charSubspaceMap F χ (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk v)
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          have hrange_eq : Set.range (charVec χ) = ⇑f '' Set.range (eigenVec F φ (n := m)) := by
            ext w; simp [charVec, f, eigenVec]
          rw [hrange_eq, ← Submodule.map_span f, hsp_m, Submodule.map_top]
          have hf_eq : f = (charSubspaceMap F χ).comp
              (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk).toLinearMap := rfl
          rw [hf_eq, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
          exact (range_charSubspaceMap F χ).1
      have hdisj_all : Disjoint
          (embedVecSubmodule F n ⊔ isotypicSubmodule F n 1)
          (⨆ χ : NontrivialChar F n, isotypicSubmodule F n χ.1) := by
        rw [Submodule.disjoint_def]
        intro v hv1 hv2
        obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hv1
        have hle_part :
            (⨆ χ : NontrivialChar F n, isotypicSubmodule F n χ.1) ≤ partialVecSubmodule F n :=
          iSup_le fun χ _ hx ↦ hx.1
        have hvpart : u1 + u2 ∈ partialVecSubmodule F n := hle_part hv2
        have hu1_zero : u1 = 0 := by
          have hu1_part : u1 ∈ partialVecSubmodule F n := by
            simpa using sub_mem hvpart hu2.1
          exact Submodule.disjoint_def.mp
            (isCompl_embedVecSubmodule_partialVecSubmodule F n).disjoint _ hu1 hu1_part
        subst hu1_zero
        rw [zero_add] at hv2 ⊢
        have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
          (fun χ : AddChar (Fin n → F) ℂ ↦
            (isotypicSubmodule F n χ).comap (partialVecSubmodule F n).subtype)).mp
          (isInternal_isotypicSubmodule F n)).1
        have hdisj1 : Disjoint
            ((isotypicSubmodule F n 1).comap (partialVecSubmodule F n).subtype)
            (⨆ χ : NontrivialChar F n,
              (isotypicSubmodule F n χ.1).comap (partialVecSubmodule F n).subtype) :=
          Disjoint.mono_right (iSup_le fun χ ↦ le_iSup₂_of_le χ.1 χ.2 le_rfl)
            (iSupIndep_def.mp hind 1)
        have hv2' : (⟨u2, hu2.1⟩ : partialVecSubmodule F n) ∈
            ⨆ χ : NontrivialChar F n,
              (isotypicSubmodule F n χ.1).comap (partialVecSubmodule F n).subtype := by
          have hsub : ⨆ χ : NontrivialChar F n, isotypicSubmodule F n χ.1 ≤
              (⨆ χ : NontrivialChar F n,
                (isotypicSubmodule F n χ.1).comap (partialVecSubmodule F n).subtype).map
                (partialVecSubmodule F n).subtype := by
            refine iSup_le fun χ w hw ↦ Submodule.mem_map.mpr ⟨⟨w, hw.1⟩, ?_, rfl⟩
            exact Submodule.mem_iSup_of_mem χ hw
          obtain ⟨y, hy, hyu⟩ := Submodule.mem_map.mp (hsub hv2)
          have hy_eq : y = ⟨u2, hu2.1⟩ := Subtype.ext hyu
          exact hy_eq ▸ hy
        exact congr_arg Subtype.val (Submodule.disjoint_def.mp hdisj1 _ hu2 hv2')
      have hind_nontriv :
          iSupIndep (fun χ : NontrivialChar F n ↦ isotypicSubmodule F n χ.1) := by
        have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
          (fun χ : AddChar (Fin n → F) ℂ ↦
            (isotypicSubmodule F n χ).comap (partialVecSubmodule F n).subtype)).mp
          (isInternal_isotypicSubmodule F n)).1
        rw [iSupIndep_def] at hind ⊢
        intro χ₀
        rw [Submodule.disjoint_def]
        intro w hw0 hwsup
        have hw_part : w ∈ partialVecSubmodule F n := hw0.1
        have hwsup' : (⟨w, hw_part⟩ : partialVecSubmodule F n) ∈
            ⨆ (χ : NontrivialChar F n) (_ : χ ≠ χ₀),
              (isotypicSubmodule F n χ.1).comap (partialVecSubmodule F n).subtype := by
          have hsub : (⨆ (χ : NontrivialChar F n) (_ : χ ≠ χ₀),
              isotypicSubmodule F n χ.1) ≤
              (⨆ (χ : NontrivialChar F n) (_ : χ ≠ χ₀),
                (isotypicSubmodule F n χ.1).comap (partialVecSubmodule F n).subtype).map
                (partialVecSubmodule F n).subtype := by
            refine iSup₂_le fun χ hne z hz ↦ Submodule.mem_map.mpr ⟨⟨z, hz.1⟩, ?_, rfl⟩
            exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hne hz)
          obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.mp (hsub hwsup)
          have hy_eq : y = ⟨w, hw_part⟩ := Subtype.ext hyw
          exact hy_eq ▸ hy
        have hle : (⨆ (χ : NontrivialChar F n) (_ : χ ≠ χ₀),
            (isotypicSubmodule F n χ.1).comap (partialVecSubmodule F n).subtype) ≤
            ⨆ (ψ : AddChar (Fin n → F) ℂ) (_ : ψ ≠ χ₀.1),
              (isotypicSubmodule F n ψ).comap (partialVecSubmodule F n).subtype :=
          iSup₂_le fun χ hne ↦
            le_iSup₂_of_le χ.1 (Subtype.coe_ne_coe.mpr hne) le_rfl
        exact congr_arg Subtype.val
          (Submodule.disjoint_def.mp (hind χ₀.1) _ hw0 (hle hwsup'))
      have hli_sigma : LinearIndependent ℂ
          (fun p : Σ _ : NontrivialChar F n, EigenIndex F (n - 1) ↦ charVec p.1 p.2) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg ⟨χ₀, β₀⟩
        rw [Fintype.sum_sigma] at hg
        have hsum0 : (∑ β : EigenIndex F (n - 1), g ⟨χ₀, β⟩ • charVec χ₀ β) = 0 := by
          have hmem1 : (∑ β : EigenIndex F (n - 1), g ⟨χ₀, β⟩ • charVec χ₀ β) ∈
              isotypicSubmodule F n χ₀.1 := by
            rw [← hsp_char χ₀]
            exact Submodule.sum_mem _ fun β _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
          have hmem2 : (∑ χ ∈ Finset.univ.erase χ₀,
              ∑ β : EigenIndex F (n - 1), g ⟨χ, β⟩ • charVec χ β) ∈
              ⨆ (χ : NontrivialChar F n) (_ : χ ≠ χ₀), isotypicSubmodule F n χ.1 := by
            refine Submodule.sum_mem _ fun χ hχ ↦ Submodule.sum_mem _ fun β _ ↦ ?_
            have hne : χ ≠ χ₀ := (Finset.mem_erase.mp hχ).1
            refine Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hne ?_)
            rw [← hsp_char χ]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
          have heq_neg : (∑ β : EigenIndex F (n - 1), g ⟨χ₀, β⟩ • charVec χ₀ β) =
              -(∑ χ ∈ Finset.univ.erase χ₀,
                ∑ β : EigenIndex F (n - 1), g ⟨χ, β⟩ • charVec χ β) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ χ₀)] at hg
            exact eq_neg_of_add_eq_zero_left hg
          exact Submodule.disjoint_def.mp (iSupIndep_def.mp hind_nontriv χ₀) _ hmem1
            (heq_neg ▸ Submodule.neg_mem _ hmem2)
        exact Fintype.linearIndependent_iff.mp (hli_char χ₀) _ hsum0 β₀
      have hrange_sigma : Set.range
          (fun p : Σ _ : NontrivialChar F n, EigenIndex F (n - 1) ↦ charVec p.1 p.2) =
          ⋃ χ : NontrivialChar F n, Set.range (charVec χ) := by
        ext w; simp
      have heq_fn : eigenVec F φ (n := n + 1) =
          (Sum.elim
            (fun s : EigenIndex F n ⊕ EigenIndex F n ↦ match s with
              | Sum.inl β => eigenVec F φ (.zero β)
              | Sum.inr β => eigenVec F φ (.one β))
            (fun p : Σ _ : NontrivialChar F n, EigenIndex F (n - 1) ↦ charVec p.1 p.2)) ∘
            eigenIndexSuccEquiv F n := by
        ext α
        cases α with
        | zero β => rfl
        | one β => rfl
        | char β χ => rfl
      refine ⟨?_, ?_⟩
      · rw [heq_fn, linearIndependent_equiv (eigenIndexSuccEquiv F n)]
        refine LinearIndependent.sum_type hli_zero_one hli_sigma ?_
        rw [hsp_zero_one, hrange_sigma, Submodule.span_iUnion]
        simp_rw [hsp_char]
        exact hdisj_all
      · have hrange_eq : Set.range (eigenVec F φ (n := n + 1)) =
            Set.range (Sum.elim
              (fun s : EigenIndex F n ⊕ EigenIndex F n ↦ match s with
                | Sum.inl β => eigenVec F φ (.zero β)
                | Sum.inr β => eigenVec F φ (.one β))
              (fun p : Σ _ : NontrivialChar F n, EigenIndex F (n - 1) ↦ charVec p.1 p.2)) := by
          conv_lhs => rw [heq_fn]
          ext w
          simp only [Set.mem_range, Function.comp_apply]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨eigenIndexSuccEquiv F n a, ha⟩,
            fun ⟨s, hs⟩ ↦ ⟨(eigenIndexSuccEquiv F n).symm s, by simp [hs]⟩⟩
        rw [top_eq_embed_sup_isotypic F n, ← hsp_zero_one, hrange_eq, Set.Sum.elim_range,
          Submodule.span_union, hrange_sigma, Submodule.span_iUnion]
        simp_rw [hsp_char]

/-- Part (ii) of Theorem 1.3 (linear independence): for $\varphi > 0$, the vectors
$\{v_\alpha \mid \alpha \in \mathcal{E}_q(n)\}$ are linearly independent. -/
theorem linearIndependent_eigenVec {φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    LinearIndependent ℂ (eigenVec F φ (n := n)) :=
  (linearIndependent_and_span_eigenVec F hφ n).1

/-- Part (ii) of Theorem 1.3 (spanning): for $\varphi > 0$, the vectors
$\{v_\alpha \mid \alpha \in \mathcal{E}_q(n)\}$ span $\mathbb{C}[B_q(n)]$. -/
theorem span_eigenVec {φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    Submodule.span ℂ (Set.range (eigenVec F φ (n := n))) = ⊤ :=
  (linearIndependent_and_span_eigenVec F hφ n).2

/-- The canonical eigenbasis $\mathcal{B}_n = (v_\alpha)_{\alpha \in \mathcal{E}_q(n)}$ of
$\mathbb{C}[B_q(n)]$ for $\varphi > 0$. -/
noncomputable def basis_eigenVec {φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    Module.Basis (EigenIndex F n) ℂ (Submodule F (Fin n → F) → ℂ) :=
  Module.Basis.mk (linearIndependent_eigenVec F hφ n)
    (fun _ _ ↦ (span_eigenVec F hφ n).symm ▸ Submodule.mem_top)

@[simp] lemma basis_eigenVec_apply {φ : ℝ} (hφ : 0 < φ) (n : ℕ) (α : EigenIndex F n) :
    basis_eigenVec F hφ n α = eigenVec F φ α :=
  Module.Basis.mk_apply _ _ α

end BasisProperty

end Papers.arxiv_2407_17796
