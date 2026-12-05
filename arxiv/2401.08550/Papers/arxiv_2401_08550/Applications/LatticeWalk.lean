module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Perturbative
public import Papers.arxiv_2401_08550.SparseEmbeddings
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Graph Negated Laplacians, 2-Local Pauli Counting, and 1D Chain Band Embeddings

Formalizes `graphNegLaplacian` (`eqn:graph-laplacian`), exact 2-local Pauli operator counting
`twoLocalPauliCount`, shifted ground-zero penalties, and band embeddings of the 1D chain
`SimpleGraph.pathGraph N` (`appendix.tex:892-904`), including the `appendix.tex:904` erratum.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ### 1. Graph Negated Laplacian (`eqn:graph-laplacian`) -/

/-- Negated graph Laplacian `L = A - D = -(G.lapMatrix ℂ)` (`eqn:graph-laplacian`). -/
def graphNegLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : TargetOp V := -(G.lapMatrix ℂ)

theorem graphNegLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphNegLaplacian G = -(G.lapMatrix ℂ) := by unfold graphNegLaplacian; rfl

theorem isHermitian_graphNegLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (graphNegLaplacian G).IsHermitian :=
  (G.isHermitian_lapMatrix ℂ).neg

theorem graphNegLaplacian_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j k : V) :
    graphNegLaplacian G j k =
      if j = k then -(G.degree j : ℂ) else if G.Adj j k then 1 else 0 := by
  rw [graphNegLaplacian_def, Matrix.neg_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hjk : j = k <;> simp [hjk]

theorem graphNegLaplacian_im {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j k : V) : (graphNegLaplacian G j k).im = 0 := by
  rw [graphNegLaplacian_apply]; split_ifs <;> simp

theorem graphNegLaplacian_submatrix_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (graphNegLaplacian H).submatrix e e = graphNegLaplacian G := by
  ext j k; rw [Matrix.submatrix_apply, graphNegLaplacian_apply, graphNegLaplacian_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, e.degree_eq]
  · simp only [hjk, ↓reduceIte, e.injective.ne hjk, e.map_rel_iff]

theorem graphNegLaplacian_boxProd {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    graphNegLaplacian (G₁ □ G₂) = graphNegLaplacian G₁ ⊗ₖ 1 + 1 ⊗ₖ graphNegLaplacian G₂ := by
  rw [graphNegLaplacian_def, lapMatrix_boxProd, graphNegLaplacian_def, graphNegLaplacian_def]
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]; ring

/-! ### 2. Hermitian Pauli Expansion and 2-Local Pauli Operator Counting -/

/-- Hermitian Pauli expansion coefficient `2^{-q} Tr(P_{a,b} H)` of `H : QubitOp q`. -/
def pauliCoeff {q : ℕ} (H : QubitOp q) (a b : QubitBasis q) : ℂ :=
  ((2 ^ q : ℕ) : ℂ)⁻¹ * (Matrix.pauliHermOp a b * H).trace

theorem pauliCoeff_def {q : ℕ} (H : QubitOp q) (a b : QubitBasis q) :
    pauliCoeff H a b = ((2 ^ q : ℕ) : ℂ)⁻¹ * (Matrix.pauliHermOp a b * H).trace := by
  unfold pauliCoeff; rfl

/-- Finset of weight-2 Hermitian Pauli strings with nonzero coefficient in `H`. -/
def twoLocalPauliSupport {q : ℕ} (H : QubitOp q) : Finset (QubitBasis q × QubitBasis q) :=
  Finset.univ.filter fun p ↦
    QuantumCode.pauliSymplecticWeight p.1 p.2 = 2 ∧ pauliCoeff H p.1 p.2 ≠ 0

theorem twoLocalPauliSupport_def {q : ℕ} (H : QubitOp q) :
    twoLocalPauliSupport H = Finset.univ.filter (fun p ↦
      QuantumCode.pauliSymplecticWeight p.1 p.2 = 2 ∧ pauliCoeff H p.1 p.2 ≠ 0) := by
  unfold twoLocalPauliSupport; rfl

/-- Exact number of distinct 2-local Pauli operators appearing with nonzero coefficient in `H`. -/
def twoLocalPauliCount {q : ℕ} (H : QubitOp q) : ℕ := (twoLocalPauliSupport H).card

theorem twoLocalPauliCount_def {q : ℕ} (H : QubitOp q) :
    twoLocalPauliCount H = (twoLocalPauliSupport H).card := by unfold twoLocalPauliCount; rfl

theorem trace_pauliHermOp_mul {q : ℕ} (a b a' b' : QubitBasis q) :
    (Matrix.pauliHermOp a b * Matrix.pauliHermOp a' b').trace =
      if a = a' ∧ b = b' then ((2 ^ q : ℕ) : ℂ) else 0 := by
  by_cases h : a = a' ∧ b = b'
  · rcases h with ⟨rfl, rfl⟩; simp [Matrix.pauliHermOp_mul_self, Fintype.card_fin, ZMod.card]
  · simp only [h, ↓reduceIte]
    have hc : Matrix.pauliOp a b = (-1 : ℂ) ^ (a ⬝ᵥ b).val • (Matrix.pauliOp a b)ᴴ := by
      rw [Matrix.pauliOp_conjTranspose, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [Matrix.pauliHermOp_eq_smul_pauliOp a b, Matrix.pauliHermOp_eq_smul_pauliOp a' b',
      smul_mul_smul_comm, Matrix.trace_smul, hc, smul_mul_assoc, Matrix.trace_smul,
      Matrix.trace_conjTranspose_pauliOp_mul]; simp [h]

theorem pauliCoeff_pauliHermOp {q : ℕ} (a b a' b' : QubitBasis q) :
    pauliCoeff (Matrix.pauliHermOp a' b') a b = if a = a' ∧ b = b' then 1 else 0 := by
  rw [pauliCoeff_def, trace_pauliHermOp_mul]
  have h2q : ((2 ^ q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  split_ifs <;> [exact inv_mul_cancel₀ h2q; exact mul_zero _]

theorem pauliCoeff_add {q : ℕ} (H₁ H₂ : QubitOp q) (a b : QubitBasis q) :
    pauliCoeff (H₁ + H₂) a b = pauliCoeff H₁ a b + pauliCoeff H₂ a b := by
  simp [pauliCoeff_def, Matrix.trace_add, mul_add]

theorem pauliCoeff_smul {q : ℕ} (c : ℂ) (H : QubitOp q) (a b : QubitBasis q) :
    pauliCoeff (c • H) a b = c * pauliCoeff H a b := by
  simp only [pauliCoeff_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

theorem pauliCoeff_sum {q : ℕ} {α : Type*} (s : Finset α) (f : α → QubitOp q)
    (a b : QubitBasis q) : pauliCoeff (∑ x ∈ s, f x) a b = ∑ x ∈ s, pauliCoeff (f x) a b := by
  simp only [pauliCoeff_def, Matrix.trace_sum, Finset.mul_sum]

theorem pauliCoeff_eq_zero_of_weight_one {q : ℕ} {H : QubitOp q}
    (hH : HasMaxPauliWeight 1 H) {a b : QubitBasis q}
    (hwt : QuantumCode.pauliSymplecticWeight a b = 2) : pauliCoeff H a b = 0 := by
  let f : QubitOp q →ₗ[ℝ] ℂ :=
    { toFun := (pauliCoeff · a b), map_add' := (pauliCoeff_add · · a b)
      map_smul' := fun r M ↦ by change pauliCoeff ((r : ℂ) • M) a b = r • pauliCoeff M a b
                                rw [pauliCoeff_smul]; rfl }
  refine Submodule.span_induction (p := fun M _ ↦ f M = 0) ?_ (by simp [f, pauliCoeff_def])
    (fun _ _ _ _ hx hy ↦ by simp [map_add, hx, hy]) (fun _ _ _ hx ↦ by simp [map_smul, hx])
    (hasMaxPauliWeight_def 1 H |>.mp hH)
  rintro M ⟨a', b', _, h⟩; change pauliCoeff M a b = 0; rw [h, pauliCoeff_pauliHermOp]
  simp [show ¬(a = a' ∧ b = b') by rintro ⟨rfl, rfl⟩; omega]

theorem twoLocalPauliCount_add_disjoint {q : ℕ} {H₁ H₂ : QubitOp q}
    (hdisj : ∀ a b : QubitBasis q, QuantumCode.pauliSymplecticWeight a b = 2 →
      pauliCoeff H₁ a b = 0 ∨ pauliCoeff H₂ a b = 0) :
    twoLocalPauliCount (H₁ + H₂) = twoLocalPauliCount H₁ + twoLocalPauliCount H₂ := by
  classical
  rw [twoLocalPauliCount_def, twoLocalPauliCount_def, twoLocalPauliCount_def, show
      twoLocalPauliSupport (H₁ + H₂) = twoLocalPauliSupport H₁ ∪ twoLocalPauliSupport H₂ by
      ext ⟨a, b⟩; simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_union, pauliCoeff_add]
      exact ⟨fun ⟨w, n⟩ ↦ (hdisj a b w).elim (fun h ↦ Or.inr ⟨w, by simpa [h] using n⟩)
        (fun h ↦ Or.inl ⟨w, by simpa [h] using n⟩), by
        rintro (⟨w, x⟩ | ⟨w, x⟩) <;> rcases hdisj a b w with h | h <;>
          first | exact absurd h x | exact ⟨w, by simp [h, x]⟩⟩,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ by
      simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases hdisj a b h1.1 with h | h <;> [exact h1.2 h; exact h2.2 h])]

theorem twoLocalPauliCount_of_hasMaxPauliWeight_le_one {q : ℕ} {W : QubitOp q}
    (hW : HasMaxPauliWeight 1 W) : twoLocalPauliCount W = 0 := by
  rw [twoLocalPauliCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ⟨a, b⟩ h; simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ,
    true_and] at h; exact h.2 (pauliCoeff_eq_zero_of_weight_one hW h.1)

theorem twoLocalPauliCount_add_weight_one {q : ℕ} {W H : QubitOp q}
    (hW : HasMaxPauliWeight 1 W) : twoLocalPauliCount (W + H) = twoLocalPauliCount H := by
  rw [twoLocalPauliCount_add_disjoint (fun a b h ↦ Or.inl (pauliCoeff_eq_zero_of_weight_one hW h)),
    twoLocalPauliCount_of_hasMaxPauliWeight_le_one hW, zero_add]

theorem pauliZAt_mul_eq_pauliHermOp {q : ℕ} (i j : Fin q) :
    pauliZAt i * pauliZAt j = Matrix.pauliHermOp 0 (Pi.single i 1 + Pi.single j 1) := by
  simp [pauliZAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.pauliOp_mul]

theorem pauliXAt_mul_eq_pauliHermOp {q : ℕ} (i j : Fin q) :
    pauliXAt i * pauliXAt j = Matrix.pauliHermOp (Pi.single i 1 + Pi.single j 1) 0 := by
  simp [pauliXAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.pauliOp_mul]

theorem pauliYAt_mul_eq_pauliHermOp {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    pauliYAt i * pauliYAt j =
      Matrix.pauliHermOp (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1) := by
  let bi : QubitBasis q := Pi.single i 1; let bj : QubitBasis q := Pi.single j 1
  have hpi : bi ⬝ᵥ bj = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hki : k = i <;> simp [bi, bj, hki, Pi.single_eq_of_ne hij]
  have h1 : ∀ a : Fin q, ∑ k : Fin q, (((Pi.single a (1 : ZMod 2) : QubitBasis q) k) *
      (Pi.single a (1 : ZMod 2) : QubitBasis q) k).val = 1 := fun a ↦ by
    rw [Finset.sum_eq_single a (fun _ _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp; rfl
  have hsum : ∑ k : Fin q, (((bi + bj) k) * ((bi + bj) k)).val = 2 := by
    rw [Finset.sum_eq_add i j hij (fun _ _ hk ↦ by
      simp [bi, bj, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [bi, bj, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]; rfl
  simp only [pauliYAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, h1, pow_one, smul_mul_smul_comm,
    Complex.I_mul_I, Matrix.pauliOp_mul, bi, bj, hpi, ZMod.val_zero, pow_zero, one_smul, hsum,
    Complex.I_sq, neg_smul]

/-- Two-bit basis support vector `e_{p.1} + e_{p.2}` on `q` qubits. -/
def pairVec {q : ℕ} (p : Fin q × Fin q) : QubitBasis q :=
  Pi.single p.1 (1 : ZMod 2) + Pi.single p.2 1

theorem pairVec_def {q : ℕ} (p : Fin q × Fin q) :
    pairVec p = Pi.single p.1 (1 : ZMod 2) + Pi.single p.2 1 := by unfold pairVec; rfl

private lemma pairVec_filter {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    (Finset.univ.filter fun k : Fin q ↦ pairVec (i, j) k ≠ 0) = {i, j} := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, pairVec, Pi.add_apply, Pi.single_apply]
  rcases eq_or_ne k i with rfl | hki <;> [simp [hij]; rcases eq_or_ne k j with rfl | hkj <;>
    simp [hki, ‹_›]]

private lemma pairVec_injOn {q : ℕ} :
    Set.InjOn (fun p : Fin q × Fin q ↦ pairVec p) {p : Fin q × Fin q | p.1 < p.2} := by
  rintro ⟨i₁, j₁⟩ (h1 : i₁ < j₁) ⟨i₂, j₂⟩ (h2 : i₂ < j₂) heq
  change pairVec (i₁, j₁) = pairVec (i₂, j₂) at heq
  have h12 : ({i₁, j₁} : Finset (Fin q)) = {i₂, j₂} := by
    rw [← pairVec_filter (Fin.ne_of_lt h1), ← pairVec_filter (Fin.ne_of_lt h2), heq]
  have hi1 : i₁ ∈ ({i₂, j₂} : Finset (Fin q)) := h12 ▸ by simp
  have hj1 : j₁ ∈ ({i₂, j₂} : Finset (Fin q)) := h12 ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi1 hj1
  rcases hi1 with ha | ha <;> rcases hj1 with hb | hb <;>
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem twoLocalPauliCount_sum_pauliHermOp {q : ℕ} {α : Type*} (S : Finset α)
    (c : α → ℂ) (a b : α → QubitBasis q) (hc : ∀ x ∈ S, c x ≠ 0)
    (hwt : ∀ x ∈ S, QuantumCode.pauliSymplecticWeight (a x) (b x) = 2)
    (hinj : Set.InjOn (fun x ↦ (a x, b x)) S) :
    twoLocalPauliCount (∑ x ∈ S, c x • Matrix.pauliHermOp (a x) (b x)) = S.card := by
  classical
  have hsup : twoLocalPauliSupport (∑ x ∈ S, c x • Matrix.pauliHermOp (a x) (b x)) =
      S.image (fun x ↦ (a x, b x)) := by
    ext ⟨u, v⟩; simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, pauliCoeff_sum]
    rw [show (∑ x ∈ S, pauliCoeff (c x • Matrix.pauliHermOp (a x) (b x)) u v) =
        ∑ x ∈ S, if (a x, b x) = (u, v) then c x else 0 from Finset.sum_congr rfl fun x _ ↦ by
      rw [pauliCoeff_smul, pauliCoeff_pauliHermOp]; by_cases h : (a x, b x) = (u, v)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; simp
      · simp [h, show ¬(u = a x ∧ v = b x) from fun ⟨h1, h2⟩ ↦ h (Prod.ext h1.symm h2.symm)]]
    refine ⟨fun ⟨_, hn⟩ ↦ ?_, fun ⟨x, hx, heq⟩ ↦ ?_⟩
    · obtain ⟨x, hx, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      by_cases heq : (a x, b x) = (u, v) <;> [exact ⟨x, hx, heq⟩; simp [heq] at hq]
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq.symm
      rw [Finset.sum_eq_single x (fun _ hy hyx ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (hinj hy hx h) hyx) (fun hm ↦ absurd hx hm)]
      exact ⟨hwt x hx, by simp [hc x hx]⟩
  rw [twoLocalPauliCount_def, hsup, Finset.card_image_of_injOn hinj]

/-- Indexed 2-local Pauli `(X, Z)` exponent pair `(0 ↦ Z⊗Z, 1 ↦ X⊗X, 2 ↦ Y⊗Y)` for counting. -/
def kindAB {q : ℕ} (k : Fin 3) (p : Fin q × Fin q) : QubitBasis q × QubitBasis q :=
  match k with | 0 => (0, pairVec p) | 1 => (pairVec p, 0) | 2 => (pairVec p, pairVec p)

theorem kindAB_zero {q : ℕ} (p : Fin q × Fin q) : kindAB 0 p = (0, pairVec p) := by
  unfold kindAB; rfl

theorem kindAB_one {q : ℕ} (p : Fin q × Fin q) : kindAB 1 p = (pairVec p, 0) := by
  unfold kindAB; rfl

theorem kindAB_two {q : ℕ} (p : Fin q × Fin q) : kindAB 2 p = (pairVec p, pairVec p) := by
  unfold kindAB; rfl

lemma twoLocalPauliCount_kind {q : ℕ} (k : Fin 3) (S : Finset (Fin q × Fin q))
    (c : Fin q × Fin q → ℂ) (hc : ∀ p ∈ S, p.1 < p.2 ∧ c p ≠ 0) :
    twoLocalPauliCount
        (∑ p ∈ S, c p • Matrix.pauliHermOp (kindAB k p).1 (kindAB k p).2) = S.card := by
  refine twoLocalPauliCount_sum_pauliHermOp S c (fun p ↦ (kindAB k p).1) (fun p ↦ (kindAB k p).2)
    (fun p hp ↦ (hc p hp).2) (fun p hp ↦ ?_) (fun p hp r hr heq ↦ ?_)
  · fin_cases k <;> simp only [kindAB, QuantumCode.pauliSymplecticWeight_def, Pi.zero_apply, ne_eq,
      not_true_eq_false, false_or, or_false, or_self] <;>
      rw [pairVec_filter (Fin.ne_of_lt (hc p hp).1), Finset.card_pair (Fin.ne_of_lt (hc p hp).1)]
  · apply pairVec_injOn (hc p hp).1 (hc r hr).1
    fin_cases k <;> simp only [kindAB, Prod.ext_iff] at heq <;> tauto

private lemma pauliCoeff_kind_zero {q : ℕ} (k : Fin 3) (S : Finset (Fin q × Fin q))
    (c : Fin q × Fin q → ℂ) (hc : ∀ p ∈ S, p.1 < p.2 ∧ c p ≠ 0) {a b : QubitBasis q}
    (h : (k = 0 ∧ a ≠ 0) ∨ (k = 1 ∧ b ≠ 0) ∨ (k = 2 ∧ (a = 0 ∨ b = 0))) :
    pauliCoeff (∑ p ∈ S, c p • Matrix.pauliHermOp (kindAB k p).1 (kindAB k p).2) a b = 0 := by
  rw [pauliCoeff_sum]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [pauliCoeff_smul, pauliCoeff_pauliHermOp]
  have hp0 : pairVec p ≠ 0 := fun h0 ↦ by
    have ha := congrFun h0 p.1; simp [pairVec, Pi.single_eq_of_ne (Fin.ne_of_lt (hc p hp).1)] at ha
  rcases h with ⟨rfl, ha⟩ | ⟨rfl, hb⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [kindAB, hp0.symm, *]

private lemma twoLocalPauliCount_kind_add_lt {q : ℕ} {k₁ k₂ : Fin 3} (hk : k₁ < k₂)
    (S₁ S₂ : Finset (Fin q × Fin q)) (c₁ c₂ : Fin q × Fin q → ℂ)
    (hc₁ : ∀ p ∈ S₁, p.1 < p.2 ∧ c₁ p ≠ 0) (hc₂ : ∀ p ∈ S₂, p.1 < p.2 ∧ c₂ p ≠ 0) :
    twoLocalPauliCount
        ((∑ p ∈ S₁, c₁ p • Matrix.pauliHermOp (kindAB k₁ p).1 (kindAB k₁ p).2) +
         (∑ p ∈ S₂, c₂ p • Matrix.pauliHermOp (kindAB k₂ p).1 (kindAB k₂ p).2)) =
      S₁.card + S₂.card := by
  rw [twoLocalPauliCount_add_disjoint ?_, twoLocalPauliCount_kind k₁ S₁ c₁ hc₁,
    twoLocalPauliCount_kind k₂ S₂ c₂ hc₂]
  intro a b hwt
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc; simp only [not_or, not_ne_iff] at hc; simp [hc.1, hc.2] at hwt
  fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
  · exact hab.imp (fun h ↦ pauliCoeff_kind_zero 0 _ _ hc₁ (Or.inl ⟨rfl, h⟩))
      (fun h ↦ pauliCoeff_kind_zero 1 _ _ hc₂ (Or.inr (Or.inl ⟨rfl, h⟩)))
  · exact (eq_or_ne a 0).elim
      (fun h ↦ Or.inr (pauliCoeff_kind_zero 2 _ _ hc₂ (Or.inr (Or.inr ⟨rfl, Or.inl h⟩))))
      (fun h ↦ Or.inl (pauliCoeff_kind_zero 0 _ _ hc₁ (Or.inl ⟨rfl, h⟩)))
  · exact (eq_or_ne b 0).elim
      (fun h ↦ Or.inr (pauliCoeff_kind_zero 2 _ _ hc₂ (Or.inr (Or.inr ⟨rfl, Or.inr h⟩))))
      (fun h ↦ Or.inl (pauliCoeff_kind_zero 1 _ _ hc₁ (Or.inr (Or.inl ⟨rfl, h⟩))))

lemma twoLocalPauliCount_kind_add {q : ℕ} {k₁ k₂ : Fin 3} (hk : k₁ ≠ k₂)
    (S₁ S₂ : Finset (Fin q × Fin q)) (c₁ c₂ : Fin q × Fin q → ℂ)
    (hc₁ : ∀ p ∈ S₁, p.1 < p.2 ∧ c₁ p ≠ 0) (hc₂ : ∀ p ∈ S₂, p.1 < p.2 ∧ c₂ p ≠ 0) :
    twoLocalPauliCount
        ((∑ p ∈ S₁, c₁ p • Matrix.pauliHermOp (kindAB k₁ p).1 (kindAB k₁ p).2) +
         (∑ p ∈ S₂, c₂ p • Matrix.pauliHermOp (kindAB k₂ p).1 (kindAB k₂ p).2)) =
      S₁.card + S₂.card := by
  rcases lt_or_gt_of_ne hk with h | h
  · exact twoLocalPauliCount_kind_add_lt h S₁ S₂ c₁ c₂ hc₁ hc₂
  · rw [add_comm, twoLocalPauliCount_kind_add_lt h S₂ S₁ c₂ c₁ hc₂ hc₁, add_comm]

lemma twoLocalPauliCount_ZZ {q : ℕ} (S : Finset (Fin q × Fin q)) (W : QubitOp q)
    (hW : HasMaxPauliWeight 1 W) (c : Fin q × Fin q → ℂ) (hc : ∀ p ∈ S, p.1 < p.2 ∧ c p ≠ 0) :
    twoLocalPauliCount (W + ∑ p ∈ S, c p • (pauliZAt p.2 * pauliZAt p.1)) = S.card := by
  rw [twoLocalPauliCount_add_weight_one hW, show (∑ p ∈ S, c p • (pauliZAt p.2 * pauliZAt p.1)) =
      ∑ p ∈ S, c p • Matrix.pauliHermOp (kindAB 0 p).1 (kindAB 0 p).2 from
      Finset.sum_congr rfl fun p _ ↦ by
        simp [kindAB, pairVec, pauliZAt_mul_eq_pauliHermOp, add_comm],
    twoLocalPauliCount_kind 0 S c hc]

lemma twoLocalPauliCount_XX {q : ℕ} (S : Finset (Fin q × Fin q)) (W : QubitOp q)
    (hW : HasMaxPauliWeight 1 W) (c : Fin q × Fin q → ℂ) (hc : ∀ p ∈ S, p.1 < p.2 ∧ c p ≠ 0) :
    twoLocalPauliCount (W + ∑ p ∈ S, c p • (pauliXAt p.2 * pauliXAt p.1)) = S.card := by
  rw [twoLocalPauliCount_add_weight_one hW, show (∑ p ∈ S, c p • (pauliXAt p.2 * pauliXAt p.1)) =
      ∑ p ∈ S, c p • Matrix.pauliHermOp (kindAB 1 p).1 (kindAB 1 p).2 from
      Finset.sum_congr rfl fun p _ ↦ by
        simp [kindAB, pairVec, pauliXAt_mul_eq_pauliHermOp, add_comm],
    twoLocalPauliCount_kind 1 S c hc]

private lemma two_dvd_mul_pred (N : ℕ) : 2 ∣ N * (N - 1) := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩ <;>
    [exact ⟨k * (2 * k - 1), by ring⟩; exact ⟨(2 * k + 1) * k, by simp; ring⟩]

lemma tri_add_self (N : ℕ) : N * (N - 1) / 2 + N = N * (N + 1) / 2 := by
  have h1 := Nat.mul_div_cancel' (two_dvd_mul_pred N)
  have h2 : 2 * (N * (N + 1) / 2) = N * (N + 1) := by
    rw [Nat.mul_comm N (N + 1)]; exact Nat.mul_div_cancel' (two_dvd_mul_pred (N + 1))
  refine Nat.eq_of_mul_eq_mul_left zero_lt_two ?_; rw [mul_add, h1, h2]
  cases N with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring

lemma card_pair_lt (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card = N * (N - 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, show (∑ y : Fin (k + 1),
        if (Fin.last k : Fin (k + 1)) < y then 1 else 0) = 0 from
      Finset.sum_eq_zero fun y _ ↦ by simp [Fin.not_lt.mpr y.le_last], add_zero]
    simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last,
      ite_true, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, ih]
    rw [Nat.succ_sub_one, Nat.mul_comm (k + 1) k]; exact tri_add_self k

lemma card_upperOffdiag_adj_eq_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2).card =
      G.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2))
    (fun _ hp ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2)
    (fun _ hp₁ _ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
  · have hp1 := (Finset.mem_filter.mp hp₁).2.1; have hp2 := (Finset.mem_filter.mp hp₂).2.1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, h2] at hp1; exact lt_asymm hp1 hp2
  · induction e using Sym2.ind with | _ u v =>
    have huv := SimpleGraph.mem_edgeFinset.mp he
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv⟩, rfl⟩
    · exact absurd huv (G.loopless.irrefl _)
    · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, huv.symm⟩, Sym2.eq_swap⟩

/-! ### 3. 1D Chain (`SimpleGraph.pathGraph N`) Band Embeddings (`appendix.tex:892-904`) -/

theorem pathGraph_degree (N : ℕ) (i : Fin N) :
    (SimpleGraph.pathGraph N).degree i =
      if N ≤ 1 then 0 else if i.1 = 0 ∨ i.1 = N - 1 then 1 else 2 := by
  have hflt : (SimpleGraph.pathGraph N).neighborFinset i =
      if hN : N ≤ 1 then ∅ else if h0 : i.1 = 0 then {⟨1, by omega⟩}
      else if hlast : i.1 = N - 1 then {⟨i.1 - 1, by omega⟩}
      else {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
    ext k; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    split_ifs <;> simp only [Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert,
      Fin.ext_iff, iff_false] <;> omega
  rw [SimpleGraph.degree, hflt]; split_ifs <;> simp [Fin.ext_iff] <;> omega

theorem pathGraph_edgeFinset_card {N : ℕ} (hN : 1 ≤ N) :
    (SimpleGraph.pathGraph N).edgeFinset.card = N - 1 := by
  rw [← card_upperOffdiag_adj_eq_edgeFinset]
  let f : Fin (N - 1) → Fin N × Fin N := fun j ↦ (⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩)
  have hinj : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (fun p ↦ p.1.1) h)
  rw [show (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧
      (SimpleGraph.pathGraph N).Adj p.1 p.2) = Finset.univ.image f by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f,
        SimpleGraph.pathGraph_adj, Finset.mem_image, Prod.ext_iff, Fin.ext_iff, Fin.lt_def]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨a.1, by omega⟩, rfl, by rcases h2 with h2 | h2 <;> [exact h2; omega]⟩,
        fun ⟨j, _⟩ ↦ ⟨by omega, Or.inl (by omega)⟩⟩,
    Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Entry characterization of `graphNegLaplacian (pathGraph N)` matching `L_chain`. -/
theorem chainNegLaplacian_eq (N : ℕ) (j k : Fin N) :
    graphNegLaplacian (SimpleGraph.pathGraph N) j k =
      if j = k then if N ≤ 1 then 0 else if j.1 = 0 ∨ j.1 = N - 1 then -1 else -2
      else if k.1 = j.1 + 1 ∨ j.1 = k.1 + 1 then 1 else 0 := by
  rw [graphNegLaplacian_apply, pathGraph_degree]; simp only [SimpleGraph.pathGraph_adj]
  by_cases hjk : j = k
  · subst hjk; simp only [ite_true]; split_ifs <;> simp
  · simp only [hjk, ite_false]; split_ifs <;> first | rfl | (exfalso; omega)

theorem chainNegLaplacian_isBandMatrix_one (N : ℕ) :
    IsBandMatrix 1 (graphNegLaplacian (SimpleGraph.pathGraph N)) := fun j k hjk ↦ by
  rw [chainNegLaplacian_eq]; by_cases hjk_eq : j = k
  · subst hjk_eq; simp at hjk
  · simp only [hjk_eq, ite_false]; split_ifs <;> [exfalso; rfl]; omega

private lemma zzLine_twoLocalPauliCount {q : ℕ} (hq : 2 ≤ q) {c : ℂ} (hc : c ≠ 0)
    (W : QubitOp q) (hW : HasMaxPauliWeight 1 W) :
    twoLocalPauliCount (W + c • ∑ j : Fin (q - 1),
      pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) = q - 1 := by
  let f : Fin (q - 1) → Fin q × Fin q := fun j ↦ (⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩)
  have hinj : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (fun p ↦ p.1.1) h)
  rw [show W + c • ∑ j : Fin (q - 1), pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩ =
      W + ∑ p ∈ Finset.univ.image f, c • (pauliZAt p.2 * pauliZAt p.1) by
      rw [Finset.smul_sum, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)],
    twoLocalPauliCount_ZZ _ W hW _ (fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩; exact ⟨by simp [f], hc⟩),
    Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma pauliXRange_self {q : ℕ} (m : ℕ) : pauliXRange (q := q) m m = 1 :=
  (fun (h : ∀ r ≤ m, pauliXRange (q := q) m r = 1) ↦ h m le_rfl) fun r hr ↦ by
    induction r with | zero => exact pauliXRange_zero _ | succ k ih =>
      rw [pauliXRange_succ]; split_ifs with h <;> [exact absurd h.1 (by omega); exact ih (by omega)]

lemma chainNegLaplacian_diag_re {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    (graphNegLaplacian (SimpleGraph.pathGraph N) j j).re =
      -2 + (if j.1 = 0 then 1 else 0) + (if j.1 = N - 1 then 1 else 0) := by
  rw [chainNegLaplacian_eq]; simp only [ite_true, show ¬ N ≤ 1 by omega, ite_false]
  by_cases h0 : j.1 = 0 <;> by_cases hl : j.1 = N - 1 <;>
    simp_all [show N - 1 ≠ 0 by omega, show (0 : ℕ) ≠ N - 1 by omega] <;> norm_num

private lemma chainNegLaplacian_diag_diff {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    (graphNegLaplacian (SimpleGraph.pathGraph N) ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
      (graphNegLaplacian (SimpleGraph.pathGraph N) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re =
      (if j.1 = 0 then -1 else 0) + (if j.1 = N - 2 then 1 else 0) := by
  rw [chainNegLaplacian_diag_re hN, chainNegLaplacian_diag_re hN]
  simp only [show j.1 + 1 ≠ 0 by omega, show j.1 ≠ N - 1 by omega,
    show (j.1 + 1 = N - 1) ↔ (j.1 = N - 2) by omega, ↓reduceIte]; split_ifs <;> norm_num

private lemma chain_diag_diff_sum {N : ℕ} (hN : 2 ≤ N) (s : Fin (N - 1) → ℝ) :
    (∑ j : Fin (N - 1), ((s j *
      ((graphNegLaplacian (SimpleGraph.pathGraph N) ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
       (graphNegLaplacian (SimpleGraph.pathGraph N) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re) : ℝ) :
        ℂ) • numberOpAt j) =
      (-s ⟨0, by omega⟩ : ℂ) • numberOpAt ⟨0, by omega⟩ +
        (s ⟨N - 2, by omega⟩ : ℂ) • numberOpAt ⟨N - 2, by omega⟩ := by
  rw [show (∑ j : Fin (N - 1), _) = ∑ j : Fin (N - 1),
      ((if j = ⟨0, by omega⟩ then (-s ⟨0, by omega⟩ : ℂ) • numberOpAt j else 0) +
       (if j = ⟨N - 2, by omega⟩ then (s ⟨N - 2, by omega⟩ : ℂ) • numberOpAt j else 0)) from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [chainNegLaplacian_diag_diff hN j, mul_add, Complex.ofReal_add, add_smul]; congr 1
      · by_cases h0 : j.1 = 0 <;> [rw [show j = ⟨0, by omega⟩ from Fin.ext h0]; skip] <;>
          simp [Fin.ext_iff, h0, neg_smul]
      · by_cases hl : j.1 = N - 2 <;> [rw [show j = ⟨N - 2, by omega⟩ from Fin.ext hl]; skip] <;>
          simp [Fin.ext_iff, hl],
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp

lemma chain_upper_offdiag {N : ℕ} (hN : 2 ≤ N) {α : Type*} [AddCommMonoid α] [Module ℂ α]
    (f : Fin N → Fin N → α) :
    (∑ j : Fin N, ∑ k : Fin N, if j < k then
        ((graphNegLaplacian (SimpleGraph.pathGraph N) j k).re : ℂ) • f j k else 0) =
      ∑ j : Fin (N - 1), f ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩; rw [Fin.sum_univ_castSucc]
  rw [show (∑ k : Fin (m + 2), if Fin.last (m + 1) < k then
      ((graphNegLaplacian (SimpleGraph.pathGraph (m + 2)) (Fin.last (m + 1)) k).re : ℂ) •
        f (Fin.last (m + 1)) k else 0) = 0 from
      Finset.sum_eq_zero fun k _ ↦ by simp [Fin.not_lt.mpr k.le_last], add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_eq_single ⟨j.1 + 1, by omega⟩ (fun k _ hk ↦ ?_)
      (fun hm ↦ absurd (Finset.mem_univ _) hm) |>.trans ?_
  · by_cases hjk : j.castSucc < k
    · have hk' := Fin.lt_def.mp hjk; dsimp at hk'; simp only [hjk, ↓reduceIte]
      rw [chainNegLaplacian_eq]
      simp [Fin.ext_iff, show j.1 ≠ k.1 by omega, show k.1 ≠ j.1 + 1 from fun h ↦ hk (Fin.ext h),
        show j.1 ≠ k.1 + 1 by omega]
    · simp [hjk]
  · have h1 : (graphNegLaplacian (SimpleGraph.pathGraph (m + 2)) j.castSucc
        ⟨j.1 + 1, by omega⟩).re = 1 := by rw [chainNegLaplacian_eq]; simp [Fin.ext_iff]
    simp [show j.castSucc < ⟨j.1 + 1, by omega⟩ from Fin.lt_def.mpr (by simp), h1]; rfl

private lemma chain_pauliXRange_offdiag {N : ℕ} (hN : 2 ≤ N) (s : Fin N → ℂ) :
    (∑ j : Fin N, ∑ k : Fin N, if hjk : j.1 < k.1 then
      pauliXRange (q := N - 1) (j.1 + 1) k.1 *
        (((graphNegLaplacian (SimpleGraph.pathGraph N) j k).re : ℂ) •
            pauliXAt ⟨j.1, by have := k.2; omega⟩ -
          (s j * ((graphNegLaplacian (SimpleGraph.pathGraph N) j k).im : ℂ)) •
            pauliYAt ⟨j.1, by have := k.2; omega⟩) else 0) = ∑ j : Fin (N - 1), pauliXAt j := by
  have h1 := chain_upper_offdiag hN (fun j k ↦ pauliXRange (q := N - 1) (j.1 + 1) k.1 *
    pauliXAt ⟨min j.1 (N - 2), by omega⟩)
  rw [← (Finset.sum_congr rfl fun j _ ↦ by simp [pauliXRange_self,
      Nat.min_eq_left (by omega : j.1 ≤ N - 2)] :
      (∑ j : Fin (N - 1), pauliXRange (q := N - 1) (j.1 + 1) (j.1 + 1) *
        pauliXAt ⟨min j.1 (N - 2), by omega⟩) = ∑ j : Fin (N - 1), pauliXAt j), ← h1]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j < k
  · have hm : min j.1 (N - 2) = j.1 := by have := k.2; have := Fin.lt_def.mp hjk; omega
    simp only [hjk, Fin.lt_def.mp hjk, ↓reduceDIte, ↓reduceIte, graphNegLaplacian_im,
      Complex.ofReal_zero, mul_zero, zero_smul, sub_zero, hm, mul_smul_comm]
  · simp only [hjk, Nat.not_lt.mpr (Fin.not_lt.mp hjk), ↓reduceDIte, ↓reduceIte]

private lemma chain_zzShift_count {N : ℕ} (hN : 2 ≤ N) {g c : ℝ} (hg : g ≠ 0) (hc : c ≠ 0)
    {Q W : QubitOp (N - 1)} (hQ : HasMaxPauliWeight 1 Q) (hW : HasMaxPauliWeight 1 W)
    (H : QubitOp (N - 1)) (h3 : 3 ≤ N → H = W + (c : ℂ) • ∑ j : Fin (N - 2),
      pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) (h2 : N = 2 → H = 0) :
    twoLocalPauliCount ((g : ℂ) • H + Q) = N - 2 := by
  by_cases hN3 : 3 ≤ N
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    rw [show (g : ℂ) • H + Q = (Q + (g : ℂ) • W) + ((g : ℂ) * (c : ℂ)) •
        ∑ j : Fin (m + 3 - 1 - 1), pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩ from by
      rw [h3 hN3, smul_add, smul_smul, add_comm _ Q, add_assoc]
      exact congrArg (fun x ↦ Q + ((g : ℂ) • W + ((g : ℂ) * (c : ℂ)) • x))
        (Finset.sum_congr rfl fun _ _ ↦ rfl),
      zzLine_twoLocalPauliCount (q := m + 3 - 1) (by omega)
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hg) (Complex.ofReal_ne_zero.mpr hc)) _
        (hasMaxPauliWeight_add hQ (hasMaxPauliWeight_smul g hW))]; omega
  · have hN2 : N = 2 := by omega
    rw [h2 hN2, smul_zero, zero_add]
    simpa [hN2] using twoLocalPauliCount_of_hasMaxPauliWeight_le_one hQ

private lemma chain_band_tail {N : ℕ} (hN : 2 ≤ N) {g c : ℝ} (hg : g ≠ 0) (hc : c ≠ 0)
    {V : Matrix (QubitBasis (N - 1)) (Fin N) ℂ} (hV : IsIsometry V) (Hpen Q W : QubitOp (N - 1))
    (hQherm : Q.IsHermitian) (hQ1 : HasMaxPauliWeight 1 Q) (hW1 : HasMaxPauliWeight 1 W)
    (h3 : 3 ≤ N → Hpen = W + (c : ℂ) • ∑ j : Fin (N - 2),
      pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) (h2 : N = 2 → Hpen = 0)
    (hcomp : Vᴴ * Q * V = graphNegLaplacian (SimpleGraph.pathGraph N))
    (hdata : Hpen.IsHermitian ∧ (V * Vᴴ) * Hpen = 0 ∧
      ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
        4 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ) :
    Vᴴ * Q * V = graphNegLaplacian (SimpleGraph.pathGraph N) ∧
    twoLocalPauliCount ((g : ℂ) • Hpen + Q) = N - 2 ∧
    ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧ ε ≤ C₂ * ‖(1 - V * Vᴴ) * Q * (V * Vᴴ)‖ / g' ∧
        IsEmbeddingWith (N - 1) η ε ((g' : ℂ) • Hpen + Q)
          (graphNegLaplacian (SimpleGraph.pathGraph N)) V U :=
  ⟨hcomp, chain_zzShift_count hN hg hc hQ1 hW1 Hpen h3 h2,
    pert_asymp_exists hV hQherm hdata.1 hdata.2.1 hcomp (by norm_num) hdata.2.2⟩

/-- Unary embedding of `L_chain` (`appendix.tex:903`) for `N ≥ 2`. -/
theorem chainNegLaplacian_unary {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let L := graphNegLaplacian (SimpleGraph.pathGraph N)
    unaryQ L = -1 - numberOpAt ⟨0, by omega⟩ + numberOpAt ⟨N - 2, by omega⟩ +
      ∑ j : Fin (N - 1), pauliXAt j ∧
    (unaryIsometry N)ᴴ * unaryQ L * unaryIsometry N = L ∧
    twoLocalPauliCount ((g : ℂ) • unaryHpenShift N + unaryQ L) = N - 2 ∧
    ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧ ε ≤ C₂ * ‖(1 - unaryIsometry N * (unaryIsometry N)ᴴ) *
        unaryQ L * (unaryIsometry N * (unaryIsometry N)ᴴ)‖ / g' ∧
        IsEmbeddingWith (N - 1) η ε ((g' : ℂ) • unaryHpenShift N + unaryQ L) L
          (unaryIsometry N) U := by
  intro L
  have hQ : unaryQ L = -1 - numberOpAt ⟨0, by omega⟩ + numberOpAt ⟨N - 2, by omega⟩ +
      ∑ j : Fin (N - 1), pauliXAt j := by
    dsimp only [L]; rw [unaryQ_def]; simp only [show 1 ≤ N by omega, ↓reduceDIte]
    have hc0 : ((graphNegLaplacian (SimpleGraph.pathGraph N) ⟨0, by omega⟩
        ⟨0, by omega⟩).re : ℂ) • (1 : QubitOp (N - 1)) = -1 := by
      rw [chainNegLaplacian_diag_re hN ⟨0, by omega⟩]; simp [show (0 : ℕ) ≠ N - 1 by omega]
      norm_num
    have hdiag := chain_diag_diff_sum hN (fun _ ↦ 1)
    simp only [one_mul, Complex.ofReal_one, neg_smul, one_smul] at hdiag
    have hoff : (∑ j : Fin N, ∑ k : Fin N, if hjk : j.1 < k.1 then
        pauliXRange (q := N - 1) (j.1 + 1) k.1 *
          (((graphNegLaplacian (SimpleGraph.pathGraph N) j k).re : ℂ) •
              pauliXAt ⟨j.1, by omega⟩ - ((graphNegLaplacian (SimpleGraph.pathGraph N) j k).im :
                ℂ) • pauliYAt ⟨j.1, by omega⟩) else 0) = ∑ j : Fin (N - 1), pauliXAt j :=
      (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        split_ifs <;> [simp; rfl]).trans (chain_pauliXRange_offdiag hN (fun _ ↦ 1))
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) hc0
      ((Finset.sum_congr rfl fun _ _ ↦ rfl).trans hdiag)) hoff).trans (by abel)
  let W : QubitOp (N - 1) :=
    pauliZAt ⟨0, by omega⟩ - pauliZAt ⟨N - 2, by omega⟩ + (((N : ℝ) - 2 : ℝ) : ℂ) • 1
  exact ⟨hQ, chain_band_tail hN hg (show (-1 : ℝ) ≠ 0 by norm_num) (isIsometry_unaryIsometry N)
    (unaryHpenShift N) (unaryQ L) W (isHermitian_unaryQ L)
    (by simpa using hasMaxPauliWeight_unaryQ_of_bound (chainNegLaplacian_isBandMatrix_one N))
    (hasMaxPauliWeight_add (hasMaxPauliWeight_sub (hasMaxPauliWeight_pauliZAt _)
      (hasMaxPauliWeight_pauliZAt _)) (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 1)))
    (fun _ ↦ by
      simp only [unaryHpenShift_def, hN, ↓reduceIte, unaryHpen_def, ↓reduceDIte, W]
      rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]; abel)
    (fun h2 ↦ by subst h2; simp [unaryHpenShift_def, unaryHpen_def, Finset.sum_empty])
    (unaryQ_compress_eq (isHermitian_graphNegLaplacian _)) (unaryHpenShift_data hN)⟩

/-- Antiferromagnetic embedding of `L_chain` (`N ≥ 2`), with exact `antiferroGamma`. -/
theorem chainNegLaplacian_antiferro {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let L := graphNegLaplacian (SimpleGraph.pathGraph N)
    antiferroGamma L = (if N % 2 = 0 then -1 else 0) ∧
    antiferroQ L = (if N % 2 = 0 then (-1 : ℂ) else 0) • 1 - numberOpAt ⟨0, by omega⟩ +
      (((-1 : ℝ) ^ N : ℝ) : ℂ) • numberOpAt ⟨N - 2, by omega⟩ +
      ∑ j : Fin (N - 1), pauliXAt j ∧
    (antiferroIsometry N)ᴴ * antiferroQ L * antiferroIsometry N = L ∧
    twoLocalPauliCount ((g : ℂ) • antiferroHpenShift N + antiferroQ L) = N - 2 ∧
    ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧ ε ≤ C₂ * ‖(1 - antiferroIsometry N * (antiferroIsometry N)ᴴ) *
        antiferroQ L * (antiferroIsometry N * (antiferroIsometry N)ᴴ)‖ / g' ∧
        IsEmbeddingWith (N - 1) η ε ((g' : ℂ) • antiferroHpenShift N + antiferroQ L) L
          (antiferroIsometry N) U := by
  intro L
  have hgam : antiferroGamma L = if N % 2 = 0 then -1 else 0 := by
    dsimp only [L]; rw [antiferroGamma_eq_odd_diff (by omega : 1 ≤ N)]
    have h0 : (graphNegLaplacian (SimpleGraph.pathGraph N) ⟨0, by omega⟩ ⟨0, by omega⟩).re =
        -1 := by rw [chainNegLaplacian_diag_re hN]; simp [show (0 : ℕ) ≠ N - 1 by omega]; norm_num
    rw [h0, show (∑ j : Fin (N - 1), if j.1 % 2 = 1 then
        (graphNegLaplacian (SimpleGraph.pathGraph N) ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
          (graphNegLaplacian (SimpleGraph.pathGraph N) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re
        else 0) = ∑ j : Fin (N - 1), if j.1 % 2 = 1 ∧ j.1 = N - 2 then 1 else 0 from
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hm : j.1 % 2 = 1 <;> [rw [chainNegLaplacian_diag_diff hN j]; simp [hm]]
        by_cases hj : j.1 = N - 2 <;> simp [hm, hj, show N - 2 ≠ 0 by omega, show j.1 ≠ 0 by omega]]
    by_cases heven : N % 2 = 0
    · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show ¬(j.1 % 2 = 1 ∧ j.1 = N - 2) by omega]]
      simp [heven]
    · rw [Finset.sum_eq_single ⟨N - 2, by omega⟩ (fun j _ hj ↦ by
        simp [Fin.ext_iff] at hj; simp [hj]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [heven, show (N - 2) % 2 = 1 by omega]
  have hQ : antiferroQ L = (if N % 2 = 0 then (-1 : ℂ) else 0) • 1 -
      numberOpAt ⟨0, by omega⟩ + (((-1 : ℝ) ^ N : ℝ) : ℂ) • numberOpAt ⟨N - 2, by omega⟩ +
      ∑ j : Fin (N - 1), pauliXAt j := by
    dsimp only [L]; rw [antiferroQ_def]; simp only [show 1 ≤ N by omega, ↓reduceDIte,
      show antiferroGamma (graphNegLaplacian (SimpleGraph.pathGraph N)) =
        if N % 2 = 0 then -1 else 0 from hgam]
    have hpow : (-1 : ℝ) ^ (N - 2) = (-1 : ℝ) ^ N := by
      rw [show N = N - 2 + 2 by omega, pow_add]; norm_num
    have hdiag := chain_diag_diff_sum hN (fun j ↦ (-1 : ℝ) ^ j.1)
    simp only [pow_zero, hpow, Complex.ofReal_one, neg_smul, one_smul] at hdiag
    have hoff : (∑ j : Fin N, ∑ k : Fin N, if hjk : j.1 < k.1 then
        pauliXRange (q := N - 1) (j.1 + 1) k.1 *
          (((graphNegLaplacian (SimpleGraph.pathGraph N) j k).re : ℂ) •
              pauliXAt ⟨j.1, by omega⟩ - ((-1 : ℝ) ^ j.1 *
                (graphNegLaplacian (SimpleGraph.pathGraph N) j k).im : ℂ) •
              pauliYAt ⟨j.1, by omega⟩) else 0) = ∑ j : Fin (N - 1), pauliXAt j :=
      (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        split_ifs <;> [push_cast; skip] <;> rfl).trans
        (chain_pauliXRange_offdiag hN (fun j ↦ ((-1 : ℝ) ^ j.1 : ℂ)))
    have hc : ((if N % 2 = 0 then (-1 : ℝ) else 0 : ℝ) : ℂ) • (1 : QubitOp (N - 1)) =
        (if N % 2 = 0 then (-1 : ℂ) else 0) • 1 := by split_ifs <;> simp
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) hc
      ((Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl).trans hdiag)) hoff).trans
      (by simp only [sub_eq_add_neg, add_assoc])
  let W : QubitOp (N - 1) := pauliZAt ⟨0, by omega⟩ +
    (((-1 : ℝ) ^ (N - 1) : ℝ) : ℂ) • pauliZAt ⟨N - 2, by omega⟩ + (((N : ℝ) - 2 : ℝ) : ℂ) • 1
  exact ⟨hgam, hQ, chain_band_tail hN hg one_ne_zero (isIsometry_antiferroIsometry N)
    (antiferroHpenShift N) (antiferroQ L) W (isHermitian_antiferroQ L)
    (by simpa using hasMaxPauliWeight_antiferroQ_of_bound (chainNegLaplacian_isBandMatrix_one N))
    (hasMaxPauliWeight_add (hasMaxPauliWeight_add (hasMaxPauliWeight_pauliZAt _)
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_pauliZAt _)))
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 1)))
    (fun _ ↦ by simp [antiferroHpenShift_def, hN, antiferroHpen_def, W]; abel)
    (fun h2 ↦ by subst h2; simp [antiferroHpenShift_def, antiferroHpen_def, Finset.sum_empty])
    (antiferroQ_compress_eq (isHermitian_graphNegLaplacian _)) (antiferroHpenShift_data hN)⟩

/-- Erratum witness (`appendix.tex:904`): printed `-2(N - 1)I` fails compression for `N ≥ 2`. -/
theorem chainNegLaplacian_antiferro_erratum {N : ℕ} (hN : 2 ≤ N) :
    let Q_err : QubitOp (N - 1) := ((-2 * ((N : ℝ) - 1) : ℝ) : ℂ) • 1 -
      numberOpAt ⟨0, by omega⟩ + (((-1 : ℝ) ^ N : ℝ) : ℂ) • numberOpAt ⟨N - 2, by omega⟩ +
      ∑ j : Fin (N - 1), pauliXAt j
    (antiferroIsometry N)ᴴ * Q_err * antiferroIsometry N ≠
      graphNegLaplacian (SimpleGraph.pathGraph N) := by
  intro Q_err h; have h00 := congrArg Complex.re (congr_fun₂ h ⟨0, by omega⟩ ⟨0, by omega⟩)
  rw [antiferroIsometry_def, basisLift_conjTranspose_mul_mul,
    chainNegLaplacian_diag_re hN ⟨0, by omega⟩] at h00
  simp only [show (0 : ℕ) ≠ N - 1 by omega, ↓reduceIte] at h00
  have hX : ∀ j : Fin (N - 1),
      pauliXAt j (antiferroCode N ⟨0, by omega⟩) (antiferroCode N ⟨0, by omega⟩) = 0 := fun j ↦ by
    rw [pauliXAt_apply]; split_ifs with eq <;> [exact absurd (congrFun eq j) (by simp); rfl]
  have htail : (-1 : ℝ) ^ N * (numberOpAt ⟨N - 2, by omega⟩ (antiferroCode N ⟨0, by omega⟩)
      (antiferroCode N ⟨0, by omega⟩)).re ≤ 0 := by
    rw [numberOpAt_apply]; simp only [antiferroCode_apply, not_lt_zero, ↓reduceIte, true_and]
    rcases Nat.mod_two_eq_zero_or_one (N - 2) with h0 | h1
    · simp [h0]
    · have hodd : Odd N := ⟨(N - 2) / 2 + 1, by omega⟩; simp [h1, hodd.neg_one_pow]
  simp only [Q_err, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, hX, Finset.sum_const_zero, add_zero,
    show numberOpAt ⟨0, by omega⟩ (antiferroCode N ⟨0, by omega⟩)
      (antiferroCode N ⟨0, by omega⟩) = 0 by simp [numberOpAt_apply]] at h00
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

end

end Papers.arxiv_2401_08550
