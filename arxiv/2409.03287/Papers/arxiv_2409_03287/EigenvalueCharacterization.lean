module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, B. R. Rakshith, Sayinath
   Udupa N. V., "On the $\mathcal{ABS}$ spectrum and energy of graphs", arXiv:2409.03287v1,
   https://arxiv.org/abs/2409.03287v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2409_03287.Defs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Papers.arxiv_2409_03287.SpectralMatrixTools
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Characterizations from the $\mathcal{ABS}$ Eigenvalues

Formalization (under standard Lean axioms) of Section 2 (`\label{sec3}`) of
"On the $\mathcal{ABS}$ spectrum and energy of graphs" (`arXiv:2409.03287`), characterizing
graphs with equal $\mathcal{ABS}$ eigenvalues, connected graphs with least $\mathcal{ABS}$
eigenvalue $\eta_n > -1$, connected graphs with two distinct $\mathcal{ABS}$ eigenvalues,
bipartite spectral symmetry, and connected bipartite graphs with three distinct $\mathcal{ABS}$
eigenvalues.

## Main declarations

- **Equal $\mathcal{ABS}$ eigenvalues** (Theorem 2.1, `\label{one eig}`):
  `all_absEigenvalues_eq_iff`.
- **Graphs with $\eta_n(G) > -1$ and complete graphs** (Theorem 2.2 `\label{minimum}`,
  Corollary 2.1 `\label{complete}`, Theorem 2.3 `\label{complete 1}`):
  `neg_one_lt_min_absEigenvalue_iff`, `min_absEigenvalue_eq_complete_iff`,
  `card_absEigenvalueFinset_eq_two_iff`.
- **Bipartite spectral symmetry and complete bipartite graphs** (Theorem 2.4, Corollary 2.2
  `\label{bipartite}`, Theorem 2.5 `\label{cbipartite}`):
  `isBipartite_iff_eigenvalues₀_symm_of_pos`, `isBipartite_iff_roots_charpoly_symm_of_pos`,
  `isBipartite_iff_absEigenvalues_symm`,
  `connected_isBipartite_card_absEigenvalueFinset_eq_three_iff`.

## Source correspondence

Corresponds to `abse.tex`, Section 2 (`\label{sec3}`):
- Theorem 2.1 (`\label{one eig}`): `all_absEigenvalues_eq_iff` (repaired `2 * p + q = |V|`).
- Theorem 2.2 (`\label{minimum}`), Corollary 2.1 (`\label{complete}`), and Theorem 2.3
  (`\label{complete 1}`): `neg_one_lt_min_absEigenvalue_iff`,
  `min_absEigenvalue_eq_complete_iff`, `card_absEigenvalueFinset_eq_two_iff`.
- Theorem 2.4, Corollary 2.2 (`\label{bipartite}`), and Theorem 2.5 (`\label{cbipartite}`):
  `isBipartite_iff_eigenvalues₀_symm_of_pos`, `isBipartite_iff_roots_charpoly_symm_of_pos`,
  `isBipartite_iff_absEigenvalues_symm`,
  `connected_isBipartite_card_absEigenvalueFinset_eq_three_iff`.

## Formalization notes

See `README.md#formalization-notes` for Theorem 2.1 (`p + q = n` corrected to `2 * p + q = n`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2409_03287

open scoped Papers.arxiv_2409_03287
open SimpleGraph Matrix

/-! ### 1. Hermitian Eigenvalue, Spectral Symmetry, and Irreducibility Helpers -/

section SharedHelpers

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩

private lemma eq_of_degree_eq_one_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y z : V} (hdx : G.degree x = 1)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  have hd1 : (G.neighborFinset x).card = 1 := (G.card_neighborFinset_eq_degree x).trans hdx
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
  have hy : y ∈ ({w} : Finset V) := hw ▸ (G.mem_neighborFinset x y).mpr hxy
  have hz : z ∈ ({w} : Finset V) := hw ▸ (G.mem_neighborFinset x z).mpr hxz
  exact (Finset.mem_singleton.mp hy).trans (Finset.mem_singleton.mp hz).symm

private lemma roots_charpoly_eq_map_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    M.charpoly.roots = Multiset.map hM.eigenvalues₀ Finset.univ.val := by
  have hchar : M.charpoly =
      ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (hM.eigenvalues₀ i)) := by
    rw [hM.charpoly_eq]
    refine (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
      _ _ fun i ↦ ?_).symm
    rw [hM.eigenvalues_apply_equivOfCardEq i]; simp
  rw [hchar, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp

private lemma eigenvalues₀_reindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (hM : M.IsHermitian) (e : m ≃ n)
    (i : Fin (Fintype.card m)) :
    (hM.submatrix e.toEmbedding).eigenvalues₀ i =
      hM.eigenvalues₀ (finCongr (Fintype.card_congr e) i) := by
  have ⟨hlo, hhi⟩ := cauchy_interlacing_submatrix hM e.toEmbedding i
  have hcard : Fintype.card n = Fintype.card m := (Fintype.card_congr e).symm
  have hidx1 : (⟨i.1 + (Fintype.card n - Fintype.card m),
      by have := i.2; omega⟩ : Fin (Fintype.card n)) = finCongr (Fintype.card_congr e) i := by
    ext; simp [hcard]
  have hidx2 : Fin.castLE (Fintype.card_le_of_embedding e.toEmbedding) i =
      finCongr (Fintype.card_congr e) i := by ext; simp
  rw [hidx1] at hlo; rw [hidx2] at hhi
  exact le_antisymm hhi hlo

private lemma minEigenvalue_mul_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (v : n → ℝ) :
    hM.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (M *ᵥ v) := by
  set lamn : ℝ := hM.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let b := hM.eigenvectorBasis
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hx_norm : ∑ i : n, (b.repr x i) ^ 2 = v ⬝ᵥ v := by
    calc ∑ i : n, (b.repr x i) ^ 2 = ‖b.repr x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      _ = ‖x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = v ⬝ᵥ v := by rw [EuclideanSpace.norm_sq_eq]; simp [x, Real.norm_eq_abs, dotProduct, sq]
  have h1 : v ⬝ᵥ (M *ᵥ v) = inner ℝ x (M.toEuclideanLin x) := by
    simp [x, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm]
  have h2 : M.toEuclideanLin x = ∑ i : n, (hM.eigenvalues i * b.repr x i) • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hM.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
      smul_smul, mul_comm]
  have hquad : v ⬝ᵥ (M *ᵥ v) = ∑ i : n, hM.eigenvalues i * (b.repr x i) ^ 2 := by
    rw [h1, h2]; conv_lhs => arg 2; rw [← b.sum_repr x]
    rw [b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [conj_trivial]; ring
  rw [hquad, ← hx_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact hM.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)

private lemma mem_finset_of_reachable_of_closed {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hclosed : ∀ w ∈ S, ∀ u : V, G.Adj w u → u ∈ S)
    {a b : V} (ha : a ∈ S) (hreach : G.Reachable a b) : b ∈ S := by
  obtain ⟨q⟩ := hreach
  revert ha
  induction q with
  | nil => exact id
  | cons hstep _ ih => intro ha; exact ih (hclosed _ ha _ hstep)

private lemma mem_pair_of_reachable_of_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V}
    (huv : G.Adj u v) (hdu1 : G.degree u = 1) (hdv1 : G.degree v = 1)
    (hreach : G.Reachable u w) : w ∈ ({u, v} : Finset V) :=
  mem_finset_of_reachable_of_closed (fun a ha b hab ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · exact Or.inr (eq_of_degree_eq_one_of_adj hdu1 hab huv)
    · exact Or.inl (eq_of_degree_eq_one_of_adj hdv1 hab huv.symm)) (by simp) hreach

private lemma absWeight_pos_of_connected_two_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 < Fintype.card V)
    {u v : V} (huv : G.Adj u v) : 0 < absWeight (G.degree u) (G.degree v) := by
  classical
  refine absWeight_pos ?_
  have hdu : 1 ≤ G.degree u := one_le_degree_of_adj huv
  have hdv : 1 ≤ G.degree v := one_le_degree_of_adj huv.symm
  by_contra hle2
  have hle2_nat : G.degree u + G.degree v ≤ 2 := by exact_mod_cast le_of_not_gt hle2
  have hdu1 : G.degree u = 1 := by omega
  have hdv1 : G.degree v = 1 := by omega
  have huniv : ({u, v} : Finset V) = Finset.univ := by
    ext w
    exact ⟨fun _ ↦ Finset.mem_univ w,
      fun _ ↦ mem_pair_of_reachable_of_deg_one huv hdu1 hdv1 (hconn u w)⟩
  have hle2_card : Fintype.card V ≤ 2 := by
    have hc := congrArg Finset.card huniv
    rw [Finset.card_univ] at hc
    calc Fintype.card V = ({u, v} : Finset V).card := hc.symm
      _ ≤ 2 := Finset.card_insert_le _ _
  omega

private lemma isIrreducible_absMatrix_of_connected_two_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 < Fintype.card V) :
    (absMatrix G).IsIrreducible := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact isIrreducible_weightedAdjMatrix_of_connected hconn
    (fun _ _ ↦ absWeight_nonneg _ _) (fun _ _ huv ↦ absWeight_pos_of_connected_two_lt hconn hn huv)

private lemma eigenvalues₀_symm_of_colorable_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (c : G.Coloring (Fin 2)) {M : Matrix V V ℝ} (hM : M.IsSymm)
    (hzero : ∀ u v : V, c u = c v → M u v = 0) (i : Fin (Fintype.card V)) :
    (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (Fin.rev i) =
      -(Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ i := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let U := Finset.univ.filter fun v : V ↦ c v = 0
  let W := Finset.univ.filter fun v : V ↦ c v = 1
  let toV : U ⊕ W → V | .inl u => u.1 | .inr w => w.1
  have hinj : Function.Injective toV := by
    rintro (u₁ | w₁) (u₂ | w₂) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso; change u₁.1 = w₂.1 at h
      have h0 := (Finset.mem_filter.mp u₁.2).2; have h1 := (Finset.mem_filter.mp w₂.2).2
      rw [h, h1] at h0; exact absurd h0 (by decide)
    · exfalso; change w₁.1 = u₂.1 at h
      have h1 := (Finset.mem_filter.mp w₁.2).2; have h0 := (Finset.mem_filter.mp u₂.2).2
      rw [h, h0] at h1; exact absurd h1 (by decide)
    · exact congrArg Sum.inr (Subtype.ext h)
  have hsurj : Function.Surjective toV := fun v ↦ by
    match hv : c v with
    | 0 => exact ⟨.inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩, rfl⟩
    | 1 => exact ⟨.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩, rfl⟩
  have hbij : Function.Bijective toV := ⟨hinj, hsurj⟩
  let e : U ⊕ W ≃ V := Equiv.ofBijective toV hbij
  let C : Matrix U W ℝ := fun u w ↦ M u.1 w.1
  have hsub_eq : M.submatrix e.toEmbedding e.toEmbedding = Matrix.blockDilation C := by
    ext (u₁ | w₁) (u₂ | w₂)
    · have h0 := hzero _ _ ((Finset.mem_filter.mp u₁.2).2.trans (Finset.mem_filter.mp u₂.2).2.symm)
      simp only [Matrix.submatrix_apply, Function.Embedding.coeFn_mk, e, Equiv.ofBijective_apply]
      simp [toV, Matrix.blockDilation_apply_inl_inl, h0]
    · simp only [Matrix.submatrix_apply, Function.Embedding.coeFn_mk, e, Equiv.ofBijective_apply,
        toV, Matrix.blockDilation_apply_inl_inr]
      rfl
    · have hsym_uw : M w₁.1 u₂.1 = M u₂.1 w₁.1 := by simpa using hM.apply u₂.1 w₁.1
      simp only [Matrix.submatrix_apply, Function.Embedding.coeFn_mk, e, Equiv.ofBijective_apply,
        toV, Matrix.blockDilation_apply_inr_inl]
      exact hsym_uw
    · have h0 := hzero _ _ ((Finset.mem_filter.mp w₁.2).2.trans (Finset.mem_filter.mp w₂.2).2.symm)
      simp only [Matrix.submatrix_apply, Function.Embedding.coeFn_mk, e, Equiv.ofBijective_apply]
      simp [toV, Matrix.blockDilation_apply_inr_inr, h0]
  let j : Fin (Fintype.card (U ⊕ W)) := finCongr (Fintype.card_congr e).symm i
  have hi_eq : i = finCongr (Fintype.card_congr e) j := by ext; simp [j]
  have hrev_eq : Fin.rev i = finCongr (Fintype.card_congr e) (Fin.rev j) := by
    ext; simp [j, Fintype.card_congr e]
  calc hH.eigenvalues₀ (Fin.rev i)
      = hH.eigenvalues₀ (finCongr (Fintype.card_congr e) (Fin.rev j)) := by rw [hrev_eq]
    _ = (hH.submatrix e.toEmbedding).eigenvalues₀ (Fin.rev j) :=
        (eigenvalues₀_reindex hH e (Fin.rev j)).symm
    _ = (Matrix.isHermitian_blockDilation C).eigenvalues₀ (Fin.rev j) := by congr 1
    _ = -(Matrix.isHermitian_blockDilation C).eigenvalues₀ j := blockDilation_eigenvalues_symm C j
    _ = -(hH.submatrix e.toEmbedding).eigenvalues₀ j := by congr 2; exact hsub_eq.symm
    _ = -hH.eigenvalues₀ (finCongr (Fintype.card_congr e) j) := by rw [eigenvalues₀_reindex hH e j]
    _ = -hH.eigenvalues₀ i := by rw [← hi_eq]

end SharedHelpers

/-! ### 2. Graphs with Equal $\mathcal{ABS}$ Eigenvalues (Theorem 2.1) -/

section EqualEigenvalues

private lemma degree_eq_one_of_adj_of_all_absEigenvalues_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hall : ∀ i j : Fin (Fintype.card V), absEigenvalues G i = absEigenvalues G j)
    {u v : V} (hadj : G.Adj u v) : G.degree u = 1 ∧ G.degree v = 1 := by
  have hall0 : ∀ i : Fin (Fintype.card V), absEigenvalues G i = 0 := fun i ↦ by
    have hsum := sum_absEigenvalues_eq_zero G
    have hconst : ∑ j : Fin (Fintype.card V), absEigenvalues G j =
        (Fintype.card V : ℝ) * absEigenvalues G i := by
      rw [Finset.sum_congr rfl fun j _ ↦ hall j i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hconst] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_pos.mpr (Fin.pos i)).ne'
  have hsq := sum_absEigenvalues_sq_eq G
  simp only [hall0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hsq
  have hcard_eq : harmonicIndex G = (G.edgeFinset.card : ℝ) := by linarith
  rw [harmonicIndex_eq_sum_edgeFinset] at hcard_eq
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ harmonicWeight (G.degree a) (G.degree b),
      fun _ _ ↦ harmonicWeight_comm _ _⟩
  have hle : ∀ e ∈ G.edgeFinset, f e ≤ 1 := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset] at he
    have hda := one_le_degree_of_adj he; have hdb := one_le_degree_of_adj he.symm
    have h2 : (2 : ℝ) ≤ (G.degree a : ℝ) + (G.degree b : ℝ) := by
      exact_mod_cast Nat.add_le_add hda hdb
    change harmonicWeight (G.degree a) (G.degree b) ≤ 1
    rw [harmonicWeight_def, div_le_one (by linarith)]; linarith
  have he_eq := (Finset.sum_eq_sum_iff_of_le hle).mp
    (by simpa [nsmul_eq_mul] using hcard_eq) s(u, v) (G.mem_edgeFinset.mpr hadj)
  change harmonicWeight (G.degree u) (G.degree v) = 1 at he_eq
  have hdu := one_le_degree_of_adj hadj; have hdv := one_le_degree_of_adj hadj.symm
  have hpos : (0 : ℝ) < (G.degree u : ℝ) + (G.degree v : ℝ) := by
    exact_mod_cast (show 0 < G.degree u + G.degree v by omega)
  rw [harmonicWeight_def, div_eq_one_iff_eq hpos.ne'] at he_eq
  have hnat : G.degree u + G.degree v = 2 := by exact_mod_cast he_eq.symm
  omega

private noncomputable def isoPK2UnionqK1OfDegreeLeOne {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hadj_deg : ∀ {u v : V}, G.Adj u v → G.degree u = 1 ∧ G.degree v = 1) :
    pK2UnionqK1 G.edgeFinset.card (Finset.univ.filter fun v : V ↦ G.degree v = 0).card ≃g G := by
  let E := G.edgeFinset
  let D₀ := Finset.univ.filter fun v : V ↦ G.degree v = 0
  have hedge_out : ∀ e : E, G.Adj e.1.out.1 e.1.out.2 ∧ s(e.1.out.1, e.1.out.2) = e.1 := fun e ↦ by
    have hq : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    exact ⟨by have hm := G.mem_edgeFinset.mp e.2; rwa [← hq, mem_edgeSet] at hm, hq⟩
  have huniq : ∀ {x y z : V}, G.Adj x y → G.Adj x z → y = z := fun hxy hxz ↦
    eq_of_degree_eq_one_of_adj (hadj_deg hxy).1 hxy hxz
  let toFun : ((Σ _ : Fin E.card, Fin 2) ⊕ Fin D₀.card) → V
    | .inl ⟨i, b⟩ => if b = 0 then (E.equivFin.symm i).1.out.1 else (E.equivFin.symm i).1.out.2
    | .inr j => (D₀.equivFin.symm j).1
  have hdeg_inl : ∀ i b, G.degree (toFun (.inl ⟨i, b⟩)) = 1 := fun i b ↦ by
    obtain ⟨hadj, _⟩ := hedge_out (E.equivFin.symm i)
    fin_cases b
    · exact (hadj_deg hadj).1
    · exact (hadj_deg hadj).2
  have hinj : Function.Injective toFun := by
    intro x y hxy
    rcases x with ⟨i₁, b₁⟩ | j₁ <;> rcases y with ⟨i₂, b₂⟩ | j₂
    · have hi : i₁ = i₂ := by
        obtain ⟨hadj₁, hq₁⟩ := hedge_out (E.equivFin.symm i₁)
        obtain ⟨hadj₂, hq₂⟩ := hedge_out (E.equivFin.symm i₂)
        set u₁ := (E.equivFin.symm i₁).1.out.1
        set v₁ := (E.equivFin.symm i₁).1.out.2
        set u₂ := (E.equivFin.symm i₂).1.out.1
        set v₂ := (E.equivFin.symm i₂).1.out.2
        have heq_edge : (E.equivFin.symm i₁).1 = (E.equivFin.symm i₂).1 := by
          rw [← hq₁, ← hq₂]
          fin_cases b₁ <;> fin_cases b₂ <;> dsimp [toFun] at hxy
          · change u₁ = u₂ at hxy; rw [hxy] at hadj₁; rw [hxy, huniq hadj₁ hadj₂]
          · change u₁ = v₂ at hxy; rw [hxy] at hadj₁
            rw [hxy, Sym2.eq_swap, huniq hadj₁ hadj₂.symm]
          · change v₁ = u₂ at hxy; rw [hxy] at hadj₁
            rw [hxy, Sym2.eq_swap, huniq hadj₁.symm hadj₂]
          · change v₁ = v₂ at hxy; rw [hxy] at hadj₁; rw [hxy, huniq hadj₁.symm hadj₂.symm]
        exact E.equivFin.symm.injective (Subtype.ext heq_edge)
      subst hi; obtain ⟨hadj₁, _⟩ := hedge_out (E.equivFin.symm i₁)
      fin_cases b₁ <;> fin_cases b₂ <;> dsimp [toFun] at hxy
      · rfl
      · exact absurd hxy hadj₁.ne
      · exact absurd hxy hadj₁.ne'
      · rfl
    · have hd1 := hdeg_inl i₁ b₁
      have hd0 : G.degree (toFun (.inr j₂)) = 0 := (Finset.mem_filter.mp (D₀.equivFin.symm j₂).2).2
      rw [hxy] at hd1; dsimp [toFun] at hd1 hd0; omega
    · have hd1 := hdeg_inl i₂ b₂
      have hd0 : G.degree (toFun (.inr j₁)) = 0 := (Finset.mem_filter.mp (D₀.equivFin.symm j₁).2).2
      rw [← hxy] at hd1; dsimp [toFun] at hd1 hd0; omega
    · exact congrArg Sum.inr (D₀.equivFin.symm.injective (Subtype.ext hxy))
  have hsurj : Function.Surjective toFun := fun v ↦ by
    rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
    · exact ⟨.inr (D₀.equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0⟩⟩), by simp [toFun]⟩
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree v ▸ hpos)
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      let i := E.equivFin ⟨s(v, w), G.mem_edgeFinset.mpr hvw⟩
      have hq : s((E.equivFin.symm i).1.out.1, (E.equivFin.symm i).1.out.2) = s(v, w) := by
        simpa [i] using (hedge_out (E.equivFin.symm i)).2
      rcases Sym2.eq_iff.mp hq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨.inl ⟨i, 0⟩, by simp [toFun, h1]⟩
      · exact ⟨.inl ⟨i, 1⟩, by simp [toFun, h2]⟩
  have hbij : Function.Bijective toFun := ⟨hinj, hsurj⟩
  refine ⟨Equiv.ofBijective toFun hbij, ?_⟩
  intro x y
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply]
  rcases x with ⟨i₁, b₁⟩ | j₁ <;> rcases y with ⟨i₂, b₂⟩ | j₂
  · constructor
    · intro hadj_lhs
      have hi : i₁ = i₂ := by
        obtain ⟨hadj₁, hq₁⟩ := hedge_out (E.equivFin.symm i₁)
        obtain ⟨hadj₂, hq₂⟩ := hedge_out (E.equivFin.symm i₂)
        have h1 : G.Adj (toFun (.inl ⟨i₁, b₁⟩)) (toFun (.inl ⟨i₁, if b₁ = 0 then 1 else 0⟩)) := by
          fin_cases b₁ <;> simp [toFun, hadj₁, hadj₁.symm]
        have h2 : G.Adj (toFun (.inl ⟨i₂, b₂⟩)) (toFun (.inl ⟨i₂, if b₂ = 0 then 1 else 0⟩)) := by
          fin_cases b₂ <;> simp [toFun, hadj₂, hadj₂.symm]
        have heq_o : toFun (.inl ⟨i₁, if b₁ = 0 then 1 else 0⟩) = toFun (.inl ⟨i₂, b₂⟩) :=
          huniq h1 hadj_lhs
        have h1' : G.Adj (toFun (.inl ⟨i₂, b₂⟩)) (toFun (.inl ⟨i₁, b₁⟩)) := heq_o ▸ h1.symm
        have heq_o₂ : toFun (.inl ⟨i₁, b₁⟩) = toFun (.inl ⟨i₂, if b₂ = 0 then 1 else 0⟩) :=
          huniq h1' h2
        have heq_edge : (E.equivFin.symm i₁).1 = (E.equivFin.symm i₂).1 := by
          rw [← hq₁, ← hq₂]
          have hp : s(toFun (.inl ⟨i₁, b₁⟩), toFun (.inl ⟨i₁, if b₁ = 0 then 1 else 0⟩)) =
              s(toFun (.inl ⟨i₂, b₂⟩), toFun (.inl ⟨i₂, if b₂ = 0 then 1 else 0⟩)) := by
            rw [heq_o, heq_o₂, Sym2.eq_swap]
          have hs₁ : s(toFun (.inl ⟨i₁, b₁⟩), toFun (.inl ⟨i₁, if b₁ = 0 then 1 else 0⟩)) =
              s((E.equivFin.symm i₁).1.out.1, (E.equivFin.symm i₁).1.out.2) := by
            fin_cases b₁ <;> [rfl; exact Sym2.eq_swap]
          have hs₂ : s(toFun (.inl ⟨i₂, b₂⟩), toFun (.inl ⟨i₂, if b₂ = 0 then 1 else 0⟩)) =
              s((E.equivFin.symm i₂).1.out.1, (E.equivFin.symm i₂).1.out.2) := by
            fin_cases b₂ <;> [rfl; exact Sym2.eq_swap]
          rwa [hs₁, hs₂] at hp
        exact E.equivFin.symm.injective (Subtype.ext heq_edge)
      subst hi
      simp only [pK2UnionqK1_adj_inl_inl, true_and]
      intro h
      subst h; exact hadj_lhs.ne rfl
    · intro hadj_rhs
      simp only [pK2UnionqK1_adj_inl_inl] at hadj_rhs
      rcases hadj_rhs with ⟨rfl, hb⟩
      obtain ⟨hadj₁, _⟩ := hedge_out (E.equivFin.symm i₁)
      fin_cases b₁ <;> fin_cases b₂ <;> simp at hb
      · simp [toFun, hadj₁]
      · simp [toFun, hadj₁.symm]
  · have hd0 : G.degree (toFun (.inr j₂)) = 0 := (Finset.mem_filter.mp (D₀.equivFin.symm j₂).2).2
    simp only [pK2UnionqK1_adj_inl_inr, iff_false]
    intro hadj; have := (hadj_deg hadj).2; omega
  · have hd0 : G.degree (toFun (.inr j₁)) = 0 := (Finset.mem_filter.mp (D₀.equivFin.symm j₁).2).2
    simp only [pK2UnionqK1_adj_inr_inl, iff_false]
    intro hadj; have := (hadj_deg hadj).1; omega
  · have hd0 : G.degree (toFun (.inr j₁)) = 0 := (Finset.mem_filter.mp (D₀.equivFin.symm j₁).2).2
    simp only [pK2UnionqK1_adj_inr_inr, iff_false]
    intro hadj; have := (hadj_deg hadj).1; omega

/-- **Theorem 2.1 (`\label{one eig}`)**: The $\mathcal{ABS}$ eigenvalues of a finite simple graph
`G` are all equal if and only if $G \cong p K_2 \cup q K_1$ with $2p + q = |V|$. -/
theorem all_absEigenvalues_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ i j : Fin (Fintype.card V), absEigenvalues G i = absEigenvalues G j) ↔
      ∃ p q : ℕ, 2 * p + q = Fintype.card V ∧ Nonempty (G ≃g pK2UnionqK1 p q) := by
  constructor
  · intro hall
    let iso := isoPK2UnionqK1OfDegreeLeOne G (degree_eq_one_of_adj_of_all_absEigenvalues_eq G hall)
    refine ⟨G.edgeFinset.card,
      (Finset.univ.filter fun v : V ↦ G.degree v = 0).card, ?_, ⟨iso.symm⟩⟩
    have hcard := Fintype.card_congr iso.toEquiv
    simp only [Fintype.card_sum, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm _ 2] at hcard
    exact hcard
  · rintro ⟨p, q, _, ⟨iso⟩⟩ i j
    have hi := congrFun (Iso.absEigenvalues_eq iso) i
    have hj := congrFun (Iso.absEigenvalues_eq iso) j
    dsimp only [Function.comp_apply] at hi hj
    rw [hi, hj]
    exact (absEigenvalues_pK2UnionqK1 p q _).trans (absEigenvalues_pK2UnionqK1 p q _).symm

end EqualEigenvalues

/-! ### 3. Graphs with $\eta_n(G) > -1$ and Complete Graph Characterizations -/

section MinEigenvalueAndComplete

private lemma absEigenvalues_pathGraph_four_last_lt_neg_one :
    absEigenvalues (SimpleGraph.pathGraph 4) ⟨3, by decide⟩ < -1 := by
  let P4 := SimpleGraph.pathGraph 4
  have hdeg0 : P4.degree 0 = 1 := by decide
  have hdeg1 : P4.degree 1 = 2 := by decide
  have hdeg2 : P4.degree 2 = 2 := by decide
  have hdeg3 : P4.degree 3 = 1 := by decide
  let a : ℝ := Real.sqrt (1 / 3); let b : ℝ := Real.sqrt (1 / 2)
  have ha_sq : a ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hb_sq : b ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ha_eq : (Real.sqrt 3)⁻¹ = a := by simp [a, one_div]
  have hb_eq : (Real.sqrt 2)⁻¹ = b := by simp [b, one_div]
  have hw01 : absMatrix P4 0 1 = a := by
    have hadj : P4.Adj 0 1 := by decide
    rw [absMatrix_apply, ite_eq_left hadj, hdeg0, hdeg1]
    norm_num [absWeight_def, ha_eq]
  have hw12 : absMatrix P4 1 2 = b := by
    have hadj : P4.Adj 1 2 := by decide
    rw [absMatrix_apply, ite_eq_left hadj, hdeg1, hdeg2]
    norm_num [absWeight_def, hb_eq]
  have hw23 : absMatrix P4 2 3 = a := by
    have hadj : P4.Adj 2 3 := by decide
    rw [absMatrix_apply, ite_eq_left hadj, hdeg2, hdeg3]
    norm_num [absWeight_def, ha_eq]
  have hsym := isSymm_absMatrix P4
  have hw10 : absMatrix P4 1 0 = a := (hsym.apply 0 1).trans hw01
  have hw21 : absMatrix P4 2 1 = b := (hsym.apply 1 2).trans hw12
  have hw32 : absMatrix P4 3 2 = a := (hsym.apply 2 3).trans hw23
  have hzero : ∀ i j : Fin 4, ¬ P4.Adj i j → absMatrix P4 i j = 0 := fun i j h ↦ by
    simp [absMatrix_apply, h]
  let v : Fin 4 → ℝ := ![1, -2, 2, -1]
  have hv0 : v 0 = 1 := rfl; have hv1 : v 1 = -2 := rfl
  have hv2 : v 2 = 2 := rfl; have hv3 : v 3 = -1 := rfl
  have hv_dot : v ⬝ᵥ v = 10 := by
    simp only [dotProduct, Fin.sum_univ_four, hv0, hv1, hv2, hv3]; norm_num
  have hquad : v ⬝ᵥ (absMatrix P4 *ᵥ v) = -8 * a - 8 * b := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    rw [hzero 0 0 (by decide), hw01, hzero 0 2 (by decide), hzero 0 3 (by decide),
      hw10, hzero 1 1 (by decide), hw12, hzero 1 3 (by decide),
      hzero 2 0 (by decide), hw21, hzero 2 2 (by decide), hw23,
      hzero 3 0 (by decide), hzero 3 1 (by decide), hw32, hzero 3 3 (by decide)]
    simp only [hv0, hv1, hv2, hv3]; ring
  have hray := minEigenvalue_mul_dotProduct_le (isHermitian_absMatrix P4) v
  have hidx : (⟨Fintype.card (Fin 4) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 4))) = ⟨3, by decide⟩ := by ext; simp
  rw [hidx, hv_dot, hquad] at hray
  change absEigenvalues (SimpleGraph.pathGraph 4) ⟨3, by decide⟩ * 10 ≤ -8 * a - 8 * b at hray
  have ha_gt : (23 : ℝ) / 40 < a := by nlinarith [Real.sqrt_nonneg (1 / 3)]
  have hb_gt : (28 : ℝ) / 40 < b := by nlinarith [Real.sqrt_nonneg (1 / 2)]
  linarith

private lemma inducedPath_minEigenvalue_le_neg_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p q r : V}
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (hadj1 : G.Adj p q) (hadj2 : G.Adj q r) (hnadj : ¬ G.Adj p r)
    (hdeg1 : 4 ≤ G.degree q + G.degree p) (hdeg2 : 4 ≤ G.degree q + G.degree r) :
    absEigenvalues G ⟨Fintype.card V - 1,
      Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨p⟩) Nat.one_pos⟩ ≤ -1 := by
  have hn3 : 3 ≤ Fintype.card V := by
    have hcard : ({p, q, r} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hqr]
      · simp [hpq, hpr]
    exact hcard ▸ Finset.card_le_univ _
  let f : Fin 3 ↪ V := ⟨![p, q, r], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hpq.symm, hqr.symm, hpr.symm]⟩
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ := (absMatrix G).submatrix f f
  have hM₃ : M₃.IsHermitian := (isHermitian_absMatrix G).submatrix f
  let a : ℝ := absWeight (G.degree q) (G.degree p)
  let b : ℝ := absWeight (G.degree q) (G.degree r)
  have ha_sq : a ^ 2 = 1 - 2 / ((G.degree q : ℝ) + (G.degree p : ℝ)) := by
    rw [absWeight_sq_eq_one_sub_harmonicWeight (by exact_mod_cast (by omega : 2 ≤ _)),
      harmonicWeight_def]
  have hb_sq : b ^ 2 = 1 - 2 / ((G.degree q : ℝ) + (G.degree r : ℝ)) := by
    rw [absWeight_sq_eq_one_sub_harmonicWeight (by exact_mod_cast (by omega : 2 ≤ _)),
      harmonicWeight_def]
  have h1le : 1 ≤ a ^ 2 + b ^ 2 := by
    have h4p : (4 : ℝ) ≤ (G.degree q : ℝ) + (G.degree p : ℝ) := by exact_mod_cast hdeg1
    have h4r : (4 : ℝ) ≤ (G.degree q : ℝ) + (G.degree r : ℝ) := by exact_mod_cast hdeg2
    have hinv1 : 2 / ((G.degree q : ℝ) + (G.degree p : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hinv2 : 2 / ((G.degree q : ℝ) + (G.degree r : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by linarith)
  have hs_ge_one : 1 ≤ s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1le
  have hf0 : f 0 = p := rfl; have hf1 : f 1 = q := rfl; have hf2 : f 2 = r := rfl
  have h00 : M₃ 0 0 = 0 := by simp [M₃, hf0]
  have h11 : M₃ 1 1 = 0 := by simp [M₃, hf1]
  have h22 : M₃ 2 2 = 0 := by simp [M₃, hf2]
  have h02 : M₃ 0 2 = 0 := by simp [M₃, hf0, hf2, hnadj]
  have h20 : M₃ 2 0 = 0 := by simp [M₃, hf0, hf2, hnadj, G.adj_comm]
  have h01 : M₃ 0 1 = a := by simp [M₃, hf0, hf1, hadj1, absWeight_comm, a]
  have h10 : M₃ 1 0 = a := by simp [M₃, hf0, hf1, hadj1.symm, a]
  have h12 : M₃ 1 2 = b := by simp [M₃, hf1, hf2, hadj2, b]
  have h21 : M₃ 2 1 = b := by simp [M₃, hf1, hf2, hadj2.symm, absWeight_comm, b]
  let v : Fin 3 → ℝ := ![a, -s, b]
  have hv0 : v 0 = a := rfl; have hv1 : v 1 = -s := rfl; have hv2 : v 2 = b := rfl
  have hv_dot : v ⬝ᵥ v = 2 * s ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three, hv0, hv1, hv2]; linarith
  have hquad : v ⬝ᵥ (M₃ *ᵥ v) = -s * (2 * s ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [hv0, hv1, hv2]; nlinarith
  have hray := minEigenvalue_mul_dotProduct_le hM₃ v
  have hidx3 : (⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 3))) = ⟨2, by decide⟩ := by ext; simp
  rw [hidx3, hv_dot, hquad] at hray
  have hM₃_le : hM₃.eigenvalues₀ ⟨2, by decide⟩ ≤ -s :=
    le_of_mul_le_mul_right hray (by positivity)
  have ⟨hinter, _⟩ := cauchy_interlacing_submatrix (isHermitian_absMatrix G) f ⟨2, by decide⟩
  have hidxV : (⟨2 + (Fintype.card V - Fintype.card (Fin 3)), by simp; omega⟩ :
      Fin (Fintype.card V)) =
      ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨p⟩) Nat.one_pos⟩ := by
    ext; simp; omega
  rw [hidxV] at hinter; exact hinter.trans (hM₃_le.trans (by linarith))

private lemma exists_nonadj_of_isEmpty_iso_top {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hnot : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h; push Not at h
  have htop : G = ⊤ := by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩
  subst htop; let e := Fintype.equivFin V
  exact hnot.false ⟨e, fun {u v} ↦ by simp [e.injective.ne_iff]⟩

private lemma exists_induced_path_three_of_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {n : ℕ} {a b : V} (p : G.Walk a b), p.length = n → a ≠ b → ¬ G.Adj a b →
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b p hlen hab hnab
    cases p with
    | nil => exact absurd rfl hab
    | cons h1 q =>
      rename_i v
      cases q with
      | nil => exact absurd h1 hnab
      | cons h2 r =>
        rename_i c
        by_cases hac : a = c
        · subst hac; exact ih r.length (by simp [← hlen]) r rfl hab hnab
        · by_cases hadj : G.Adj a c
          · exact ih (r.length + 1) (by simp [← hlen]) (.cons hadj r) rfl hab hnab
          · exact ⟨a, v, c, h1.ne, h2.ne, hac, h1, h2, hadj⟩

private noncomputable def isoPathGraphThree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 3) {x y z : V}
    (hxy_ne : x ≠ y) (hyz_ne : y ≠ z) (hxz_ne : x ≠ z)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hnxz : ¬ G.Adj x z) :
    SimpleGraph.pathGraph 3 ≃g G := by
  have hcov : ({x, y, z} : Finset V) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact hcard.symm
    · simp [hyz_ne]
    · simp [hxy_ne, hxz_ne]
  let f : Fin 3 → V := ![x, y, z]
  have hfinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, hxy_ne.symm, hyz_ne.symm, hxz_ne.symm]
  have hfsurj : Function.Surjective f := fun w ↦ by
    have hw : w ∈ ({x, y, z} : Finset V) := hcov ▸ Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hbij : Function.Bijective f := ⟨hfinj, hfsurj⟩
  refine ⟨Equiv.ofBijective f hbij, fun {i j} ↦ ?_⟩
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply]; dsimp only [f]
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 =>
      exact ⟨fun h ↦ absurd h (G.loopless.irrefl _), fun h ↦ absurd h (by decide)⟩
  | 0, 1 => exact ⟨fun _ ↦ by decide, fun _ ↦ hxy⟩
  | 1, 0 => exact ⟨fun _ ↦ by decide, fun _ ↦ hxy.symm⟩
  | 1, 2 => exact ⟨fun _ ↦ by decide, fun _ ↦ hyz⟩
  | 2, 1 => exact ⟨fun _ ↦ by decide, fun _ ↦ hyz.symm⟩
  | 0, 2 => exact ⟨fun h ↦ absurd h hnxz, fun h ↦ absurd h (by decide)⟩
  | 2, 0 => exact ⟨fun h ↦ absurd h.symm hnxz, fun h ↦ absurd h (by decide)⟩

private noncomputable def isoPathGraphFour {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {s a y c : V} (huniv : ({s, a, y, c} : Finset V) = Finset.univ)
    (has : G.Adj s a) (hay : G.Adj a y) (hyc : G.Adj y c)
    (hsy : s ≠ y) (hsc : s ≠ c) (hac : a ≠ c)
    (hnsy : ¬ G.Adj s y) (hnac : ¬ G.Adj a c) (hnsc : ¬ G.Adj s c) :
    SimpleGraph.pathGraph 4 ≃g G := by
  let f : Fin 4 → V := ![s, a, y, c]
  have hfinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, has.ne, hay.ne, hyc.ne]
  have hfsurj : Function.Surjective f := fun w ↦ by
    have hw : w ∈ ({s, a, y, c} : Finset V) := huniv ▸ Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hbij : Function.Bijective f := ⟨hfinj, hfsurj⟩
  refine ⟨Equiv.ofBijective f hbij, fun {i j} ↦ ?_⟩
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply]; dsimp only [f]
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 =>
      exact ⟨fun h ↦ absurd h (G.loopless.irrefl _), fun h ↦ absurd h (by decide)⟩
  | 0, 1 => exact ⟨fun _ ↦ by decide, fun _ ↦ has⟩
  | 1, 0 => exact ⟨fun _ ↦ by decide, fun _ ↦ has.symm⟩
  | 1, 2 => exact ⟨fun _ ↦ by decide, fun _ ↦ hay⟩
  | 2, 1 => exact ⟨fun _ ↦ by decide, fun _ ↦ hay.symm⟩
  | 2, 3 => exact ⟨fun _ ↦ by decide, fun _ ↦ hyc⟩
  | 3, 2 => exact ⟨fun _ ↦ by decide, fun _ ↦ hyc.symm⟩
  | 0, 2 => exact ⟨fun h ↦ absurd h hnsy, fun h ↦ absurd h (by decide)⟩
  | 2, 0 => exact ⟨fun h ↦ absurd h.symm hnsy, fun h ↦ absurd h (by decide)⟩
  | 1, 3 => exact ⟨fun h ↦ absurd h hnac, fun h ↦ absurd h (by decide)⟩
  | 3, 1 => exact ⟨fun h ↦ absurd h.symm hnac, fun h ↦ absurd h (by decide)⟩
  | 0, 3 => exact ⟨fun h ↦ absurd h hnsc, fun h ↦ absurd h (by decide)⟩
  | 3, 0 => exact ⟨fun h ↦ absurd h.symm hnsc, fun h ↦ absurd h (by decide)⟩

/-- **Theorem 2.2 (`\label{minimum}`)**: A connected finite simple graph `G` on $n$ vertices has
least $\mathcal{ABS}$ eigenvalue $\eta_n(G) > -1$ if and only if $G \cong K_n$ or $G \cong P_3$. -/
theorem neg_one_lt_min_absEigenvalue_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    -1 < absEigenvalues G ⟨Fintype.card V - 1,
        Nat.sub_lt (@Fintype.card_pos _ _ hconn.nonempty) Nat.one_pos⟩ ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) ∨
        Nonempty (G ≃g SimpleGraph.pathGraph 3) := by
  have : Nonempty V := hconn.nonempty
  set n := Fintype.card V
  let last : Fin n := ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  constructor
  · intro hgt
    by_contra hneither; push Not at hneither
    obtain ⟨hnot_top, hnot_P3⟩ := hneither
    obtain ⟨u₀, v₀, huv₀, hnuv₀⟩ := exists_nonadj_of_isEmpty_iso_top G hnot_top
    obtain ⟨p⟩ := hconn u₀ v₀
    obtain ⟨x, y, z, hxy_ne, hyz_ne, hxz_ne, hxy, hyz, hnxz⟩ :=
      exists_induced_path_three_of_walk p rfl huv₀ hnuv₀
    have hn3 : 3 ≤ n := by
      have hcard : ({x, y, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz_ne]
        · simp [hxy_ne, hxz_ne]
      exact hcard ▸ Finset.card_le_univ _
    have hn4 : 4 ≤ n := by
      by_contra hlt4
      exact hnot_P3.false
        (isoPathGraphThree G (by omega) hxy_ne hyz_ne hxz_ne hxy hyz hnxz).symm
    have hdx1 := one_le_degree_of_adj hxy; have hdz1 := one_le_degree_of_adj hyz.symm
    have hdy2 : 2 ≤ G.degree y := by
      have hsub : ({x, z} : Finset V) ⊆ G.neighborFinset y := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [G.mem_neighborFinset]; rcases hw with rfl | rfl <;> [exact hxy.symm; exact hyz]
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_pair hxz_ne).symm ▸ Finset.card_le_card hsub
    by_cases hdy3 : 3 ≤ G.degree y
    · exact not_lt_of_ge
        (inducedPath_minEigenvalue_le_neg_one G hxy_ne hyz_ne hxz_ne hxy hyz hnxz
          (by omega) (by omega)) hgt
    · have hy_nbrs : ∀ w : V, G.Adj y w ↔ w = x ∨ w = z := fun w ↦ by
        have heq_set : ({x, z} : Finset V) = G.neighborFinset y := by
          apply Finset.eq_of_subset_of_card_le
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rw [G.mem_neighborFinset]; rcases hu with rfl | rfl <;> [exact hxy.symm; exact hyz]
          · rw [G.card_neighborFinset_eq_degree, Finset.card_pair hxz_ne]; omega
        rw [← G.mem_neighborFinset, ← heq_set, Finset.mem_insert, Finset.mem_singleton]
      by_cases hdxz2 : 2 ≤ G.degree x ∧ 2 ≤ G.degree z
      · exact not_lt_of_ge
          (inducedPath_minEigenvalue_le_neg_one G hxy_ne hyz_ne hxz_ne hxy hyz hnxz
            (by omega) (by omega)) hgt
      · have hcase_chain : ∀ {a c : V}, G.Adj a y → G.Adj y c → a ≠ c → ¬ G.Adj a c →
            G.degree c = 1 → (∀ w : V, G.Adj y w ↔ w = a ∨ w = c) → False := by
          intro a c hay hyc hac hnac hdc1 hy_ac
          have hc_nbr : ∀ w : V, G.Adj c w ↔ w = y := fun w ↦
            ⟨fun hcw ↦ eq_of_degree_eq_one_of_adj hdc1 hcw hyc.symm, fun hwy ↦ hwy ▸ hyc.symm⟩
          have ha_nbr_ne_y : ∃ s : V, G.Adj a s ∧ s ≠ y := by
            by_contra hno; push Not at hno
            have hclosed : ∀ w ∈ ({a, y, c} : Finset V), ∀ u : V, G.Adj w u →
                u ∈ ({a, y, c} : Finset V) := by
              intro w hw u hwu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
              rcases hw with rfl | rfl | rfl
              · exact Or.inr (Or.inl (hno u hwu))
              · rcases (hy_ac u).mp hwu with hu | hu <;> simp [hu]
              · exact Or.inr (Or.inl ((hc_nbr u).mp hwu))
            have huniv : ({a, y, c} : Finset V) = Finset.univ := by
              ext u
              exact ⟨fun _ ↦ Finset.mem_univ u,
                fun _ ↦ mem_finset_of_reachable_of_closed hclosed (by simp) (hconn y u)⟩
            have hle3 : n ≤ 3 := by
              have hc := congrArg Finset.card huniv; rw [Finset.card_univ] at hc
              calc n = ({a, y, c} : Finset V).card := hc.symm
                _ ≤ 3 := by
                    refine (Finset.card_insert_le _ _).trans ?_
                    have := Finset.card_insert_le y ({c} : Finset V); simp at this ⊢; omega
            omega
          obtain ⟨s, has, hsy⟩ := ha_nbr_ne_y
          have hsc : s ≠ c := fun hsc ↦ hnac (hsc ▸ has)
          have hnsy : ¬ G.Adj s y := fun hsy_adj ↦ by
            rcases (hy_ac s).mp hsy_adj.symm with hsa | hsc'
            · exact has.ne hsa.symm
            · exact hsc hsc'
          have hda2 : 2 ≤ G.degree a := by
            have hsub : ({s, y} : Finset V) ⊆ G.neighborFinset a := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [G.mem_neighborFinset]; rcases hw with rfl | rfl <;> [exact has; exact hay]
            rw [← G.card_neighborFinset_eq_degree]
            exact (Finset.card_pair hsy).symm ▸ Finset.card_le_card hsub
          by_cases hds2 : 2 ≤ G.degree s
          · exact not_lt_of_ge
              (inducedPath_minEigenvalue_le_neg_one G has.ne' hay.ne hsy has.symm hay hnsy
                (by omega) (by omega)) hgt
          · have hds1 : G.degree s = 1 := by
              have := one_le_degree_of_adj has.symm; omega
            by_cases hda3 : 3 ≤ G.degree a
            · obtain ⟨r, har⟩ := Finset.exists_mem_ne
                (by rw [G.card_neighborFinset_eq_degree]; omega : 1 < (G.neighborFinset a).card) s
              have har_adj : G.Adj a r := (G.mem_neighborFinset a r).mp har.1
              have hdr1 := one_le_degree_of_adj har_adj.symm
              have hsr : s ≠ r := har.2.symm
              have hnsr : ¬ G.Adj s r := fun hsr_adj ↦
                har_adj.ne (eq_of_degree_eq_one_of_adj hds1 has.symm hsr_adj)
              exact not_lt_of_ge
                (inducedPath_minEigenvalue_le_neg_one G has.ne' har_adj.ne hsr has.symm har_adj hnsr
                  (by omega) (by omega)) hgt
            · have ha_nbrs : ∀ w : V, G.Adj a w ↔ w = s ∨ w = y := fun w ↦ by
                have heq_set : ({s, y} : Finset V) = G.neighborFinset a := by
                  apply Finset.eq_of_subset_of_card_le
                  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rw [G.mem_neighborFinset]; rcases hu with rfl | rfl <;> [exact has; exact hay]
                  · rw [G.card_neighborFinset_eq_degree, Finset.card_pair hsy]; omega
                rw [← G.mem_neighborFinset, ← heq_set, Finset.mem_insert, Finset.mem_singleton]
              have hs_nbr : ∀ w : V, G.Adj s w ↔ w = a := fun w ↦
                ⟨fun hsw ↦ eq_of_degree_eq_one_of_adj hds1 hsw has.symm, fun hwa ↦ hwa ▸ has.symm⟩
              have hclosed : ∀ w ∈ ({s, a, y, c} : Finset V), ∀ u : V, G.Adj w u →
                  u ∈ ({s, a, y, c} : Finset V) := by
                intro w hw u hwu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
                rcases hw with rfl | rfl | rfl | rfl
                · exact Or.inr (Or.inl ((hs_nbr u).mp hwu))
                · rcases (ha_nbrs u).mp hwu with hu | hu <;> simp [hu]
                · rcases (hy_ac u).mp hwu with hu | hu <;> simp [hu]
                · exact Or.inr (Or.inr (Or.inl ((hc_nbr u).mp hwu)))
              have huniv : ({s, a, y, c} : Finset V) = Finset.univ := by
                ext u
                exact ⟨fun _ ↦ Finset.mem_univ u,
                  fun _ ↦ mem_finset_of_reachable_of_closed hclosed (by simp) (hconn y u)⟩
              let iso4 := isoPathGraphFour G huniv has.symm hay hyc hsy hsc hac hnsy hnac
                (fun h ↦ hac.symm ((hs_nbr c).mp h))
              have hcard4 : Fintype.card V = 4 := (Fintype.card_congr iso4.toEquiv).symm
              have heig4 := congrFun (Iso.absEigenvalues_eq iso4.symm) last
              dsimp only [Function.comp_apply] at heig4
              have hidx4 : finCongr (Fintype.card_congr iso4.symm.toEquiv) last =
                  ⟨3, by decide⟩ := by
                ext; simp [last, n, hcard4]
              rw [heig4, hidx4] at hgt
              exact not_lt_of_gt absEigenvalues_pathGraph_four_last_lt_neg_one hgt
        by_cases hdz_eq1 : G.degree z = 1
        · exact False.elim (hcase_chain hxy hyz hxz_ne hnxz hdz_eq1 hy_nbrs)
        · exact False.elim (hcase_chain hyz.symm hxy.symm hxz_ne.symm
            (fun h ↦ hnxz h.symm) (by omega) fun w ↦ (hy_nbrs w).trans or_comm)
  · rintro (h | h)
    · obtain ⟨iso⟩ := h
      have heig := congrFun (Iso.absEigenvalues_eq iso) last
      dsimp only [Function.comp_apply] at heig; rw [heig]
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := V))) with hn1 | hn2
      · have hidx0 : finCongr (Fintype.card_congr iso.toEquiv) last =
            ⟨0, by simp [← hn1]⟩ := by ext; simp [last, n, ← hn1]
        rw [hidx0, absEigenvalues_top_zero (by omega)]; simp [← hn1]
      · have hpos_idx : 0 < (finCongr (Fintype.card_congr iso.toEquiv) last).1 := by
          simp [last, n]; omega
        rw [absEigenvalues_top_of_pos hpos_idx]
        have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hlt1 : Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) < 1 := by
          rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]; linarith
        linarith
    · obtain ⟨iso⟩ := h
      have hcard3 : n = 3 := Fintype.card_congr iso.toEquiv
      have heig := congrFun (Iso.absEigenvalues_eq iso) last
      dsimp only [Function.comp_apply] at heig
      have hidx2 : finCongr (Fintype.card_congr iso.toEquiv) last = 2 := by
        ext; simp [last, hcard3]
      rw [heig, hidx2, absEigenvalues_pathGraph_three_two]
      have hlt1 : Real.sqrt (2 / 3) < 1 := by
        rw [Real.sqrt_lt' one_pos, one_pow]; norm_num
      linarith

/-- **Corollary 2.1 (`\label{complete}`)**: A connected finite simple graph `G` of order
$n \ge 2$ satisfies $\eta_n(G) = -\sqrt{\frac{n - 2}{n - 1}}$ if and only if $G \cong K_n$. -/
theorem min_absEigenvalue_eq_complete_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    absEigenvalues G ⟨Fintype.card V - 1,
        Nat.sub_lt (@Fintype.card_pos _ _ hconn.nonempty) Nat.one_pos⟩ =
        -Real.sqrt (((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1)) ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  have : Nonempty V := hconn.nonempty
  set n := Fintype.card V
  let last : Fin n := ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  constructor
  · intro heq
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt1 : Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]; linarith
    rcases (neg_one_lt_min_absEigenvalue_iff G hconn).mp (by linarith) with htop | hP3
    · exact htop
    · exfalso
      obtain ⟨iso⟩ := hP3
      have hcard3 : n = 3 := Fintype.card_congr iso.toEquiv
      have heig3 := congrFun (Iso.absEigenvalues_eq iso) last
      dsimp only [Function.comp_apply] at heig3
      have hidx2 : finCongr (Fintype.card_congr iso.toEquiv) last = 2 := by
        ext; simp [last, hcard3]
      rw [heig3, hidx2, absEigenvalues_pathGraph_three_two] at heq
      have hsq_eq : Real.sqrt (2 / 3) ^ 2 =
          Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ 2 := by congr 1; linarith
      rw [Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), hcard3] at hsq_eq
      norm_num at hsq_eq
  · rintro ⟨iso⟩
    have heig := congrFun (Iso.absEigenvalues_eq iso) last
    dsimp only [Function.comp_apply] at heig
    have hpos_idx : 0 < (finCongr (Fintype.card_congr iso.toEquiv) last).1 := by
      simp [last, n]; omega
    rw [heig, absEigenvalues_top_of_pos hpos_idx]

/-- **Theorem 2.3 (`\label{complete 1}`)**: A connected finite simple graph `G` of order
$n > 2$ has exactly two distinct $\mathcal{ABS}$ eigenvalues if and only if $G \cong K_n$. -/
theorem card_absEigenvalueFinset_eq_two_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 < Fintype.card V) :
    (absEigenvalueFinset G).card = 2 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  have : Nonempty V := hconn.nonempty
  set n := Fintype.card V
  let i₀ : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  constructor
  · intro hcard2
    have hirr := isIrreducible_absMatrix_of_connected_two_lt G hconn hn
    have hlt_top : ∀ i : Fin n, 0 < i.1 → absEigenvalues G i < absEigenvalues G i₀ := fun i hi ↦ by
      simpa [absSpectralRadius_def, weightedSpectralRadius_def, absEigenvalues_def, i₀] using
        weightedAdjEigenvalues_lt_of_isIrreducible absWeight_comm hirr hi
    have htail_eq : ∀ i : Fin n, 0 < i.1 → absEigenvalues G i = absEigenvalues G last := by
      intro i hi
      apply le_antisymm _
        ((isHermitian_absMatrix G).eigenvalues₀_antitone
          (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)))
      by_contra hlt_i; push Not at hlt_i
      have hsub : ({absEigenvalues G i₀, absEigenvalues G i, absEigenvalues G last} :
          Finset ℝ) ⊆ absEigenvalueFinset G := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_absEigenvalueFinset_iff_exists]
        rcases hx with rfl | rfl | rfl <;> [exact ⟨i₀, rfl⟩; exact ⟨i, rfl⟩; exact ⟨last, rfl⟩]
      have hcard3 : ({absEigenvalues G i₀, absEigenvalues G i, absEigenvalues G last} :
          Finset ℝ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · have hne_i : absEigenvalues G i ≠ absEigenvalues G last := hlt_i.ne'
          simp [hne_i]
        · have h1 := hlt_top i hi; have h2 := hlt_top last (by simp [last]; omega)
          simp [h1.ne', h2.ne']
      exact absurd (hcard3 ▸ Finset.card_le_card hsub) (by omega)
    have hsum0 := sum_absEigenvalues_eq_zero G
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum0
    have herase_sum : ∑ i ∈ Finset.univ.erase i₀, absEigenvalues G i =
        ((n : ℝ) - 1) * absEigenvalues G last := by
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, absEigenvalues G i =
          ∑ _i ∈ Finset.univ.erase i₀, absEigenvalues G last :=
        Finset.sum_congr rfl fun i hi ↦ htail_eq i (Nat.pos_of_ne_zero fun h0 ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h0))
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (show 1 ≤ Fintype.card V by omega), Nat.cast_one]
    rw [herase_sum] at hsum0
    let e := Fintype.equivFin V
    let K := (⊤ : SimpleGraph (Fin (Fintype.card V)))
    let B : Matrix V V ℝ := (absMatrix K).submatrix e e
    have hB_herm : B.IsHermitian := (isHermitian_absMatrix K).submatrix e.toEmbedding
    have hle_B : ∀ u v : V, absMatrix G u v ≤ B u v := fun u v ↦ by
      by_cases huv : G.Adj u v
      · have hne : e u ≠ e v := e.injective.ne huv.ne
        have hdu_le : G.degree u ≤ Fintype.card V - 1 :=
          Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
        have hdv_le : G.degree v ≤ Fintype.card V - 1 :=
          Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
        have hdu1 := one_le_degree_of_adj huv; have hdv1 := one_le_degree_of_adj huv.symm
        simp only [absMatrix_apply, huv, ↓reduceIte, B, Matrix.submatrix_apply, K, top_adj]
        rw [ite_eq_left hne]
        have hdeg_top : (⊤ : SimpleGraph (Fin (Fintype.card V))).degree (e u) =
            Fintype.card V - 1 := by simp
        have hdeg_top' : (⊤ : SimpleGraph (Fin (Fintype.card V))).degree (e v) =
            Fintype.card V - 1 := by simp
        rw [hdeg_top, hdeg_top']
        have hpos_deg : (0 : ℝ) < (G.degree u : ℝ) + (G.degree v : ℝ) := by
          exact_mod_cast (by omega : 0 < G.degree u + G.degree v)
        have hle_deg : (G.degree u : ℝ) + (G.degree v : ℝ) ≤
            ((Fintype.card V - 1 : ℕ) : ℝ) + ((Fintype.card V - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : G.degree u + G.degree v ≤
            (Fintype.card V - 1) + (Fintype.card V - 1))
        exact absWeight_le_of_le hpos_deg hle_deg
      · by_cases huv_eq : u = v
        · subst huv_eq; simp [B]
        · have hne : e u ≠ e v := e.injective.ne huv_eq
          simp only [absMatrix_apply, huv, ↓reduceIte, B, Matrix.submatrix_apply, K, top_adj]
          rw [ite_eq_left hne]
          exact absWeight_nonneg _ _
    have hnn_G : ∀ u v : V, 0 ≤ absMatrix G u v := fun u v ↦ by
      simp only [absMatrix_apply]; split_ifs <;> [exact absWeight_nonneg _ _; exact le_rfl]
    have hmax_le := maxEigenvalue_mono_of_nonneg (isHermitian_absMatrix G) hB_herm hnn_G hle_B
    have hB_top : hB_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
      have hre := eigenvalues₀_reindex (isHermitian_absMatrix K) e ⟨0, Fintype.card_pos⟩
      have hidx0 : finCongr (Fintype.card_congr e) ⟨0, Fintype.card_pos⟩ =
          ⟨0, by simp; omega⟩ := by ext; simp
      rw [hre, hidx0]; exact absEigenvalues_top_zero (by omega)
    change absEigenvalues G i₀ ≤ hB_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ at hmax_le
    rw [hB_top] at hmax_le
    have hn_real : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hneg_last_le : -absEigenvalues G last ≤ Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
      nlinarith
    have hlt1 : Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]; linarith
    rcases (neg_one_lt_min_absEigenvalue_iff G hconn).mp (by linarith) with htop | hP3
    · exact htop
    · exfalso
      obtain ⟨iso⟩ := hP3
      have heq_set := Iso.absEigenvalueFinset_eq iso
      have hP3_card : (absEigenvalueFinset (SimpleGraph.pathGraph 3)).card = 3 := by
        rw [absEigenvalueFinset_def, roots_charpoly_absMatrix_pathGraph_three]
        have hs_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
        simp only [Multiset.toFinset_add, Multiset.toFinset_singleton, Finset.singleton_union]
        rw [Finset.union_singleton, Finset.card_insert_of_notMem,
          Finset.card_pair (show Real.sqrt (2 / 3) ≠ -Real.sqrt (2 / 3) by linarith)]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hs_pos.ne, (neg_ne_zero.mpr hs_pos.ne').symm⟩
      rw [heq_set, hP3_card] at hcard2; omega
  · rintro ⟨iso⟩
    rw [Iso.absEigenvalueFinset_eq iso, absEigenvalueFinset_def,
      roots_charpoly_absMatrix_top (by omega)]
    have hn_real : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let c : ℝ := Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
    have hne_zero : n - 1 ≠ 0 := by omega
    rw [Multiset.toFinset_add, Multiset.toFinset_singleton, Multiset.toFinset_replicate,
      ite_eq_right (fun h ↦ absurd h hne_zero), Finset.union_singleton, Finset.card_pair]
    nlinarith

end MinEigenvalueAndComplete

/-! ### 4. Bipartite Spectral Symmetry and Complete Bipartite Characterization -/

section BipartiteCharacterization

private lemma matrix_pow_nonneg_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hnn : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : n) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hnn i x) (ih x j)

private lemma matrix_pow_apply_pos_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hnn : ∀ u v, 0 ≤ M u v)
    {a b : V} (p : G.Walk a b) (hp : ∀ {u v : V}, s(u, v) ∈ p.edges → 0 < M u v) :
    0 < (M ^ p.length) a b := by
  induction p with
  | nil => simp
  | @cons u c d hadj q ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    have hterm_nn : ∀ x : V, 0 ≤ M u x * (M ^ q.length) x d := fun x ↦
      mul_nonneg (hnn u x) (matrix_pow_nonneg_of_nonneg hnn q.length x d)
    have huc : 0 < M u c := hp (by simp [SimpleGraph.Walk.edges_cons])
    have hcd : 0 < (M ^ q.length) c d := ih fun he ↦ hp (by simp [SimpleGraph.Walk.edges_cons, he])
    exact lt_of_lt_of_le (mul_pos huc hcd)
      (Finset.single_le_sum (fun x _ ↦ hterm_nn x) (Finset.mem_univ c))

private lemma walk_parity_of_adj_deg_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hadj : G.Adj u v) (hdu : G.degree u = 1) (hdv : G.degree v = 1) :
    ∀ {x y : V} (p : G.Walk x y), (x = u ∨ x = v) →
      (y = u ∨ y = v) ∧ (Even p.length ↔ x = y) := by
  intro x y p hx
  induction p with
  | nil => exact ⟨hx, by simp⟩
  | @cons a b c hab q ih =>
    have hb : b = u ∨ b = v := by
      rcases hx with rfl | rfl
      · exact Or.inr (eq_of_degree_eq_one_of_adj hdu hab hadj)
      · exact Or.inl (eq_of_degree_eq_one_of_adj hdv hab hadj.symm)
    obtain ⟨hy, hpar⟩ := ih hb
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    refine ⟨hy, ?_⟩
    rcases hx with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [hadj.ne, hadj.ne']

private lemma not_mem_edges_odd_closed_walk_of_deg_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} (w : G.Walk z z) (hodd : Odd w.length)
    {u v : V} (hadj : G.Adj u v) (hdu : G.degree u = 1) (hdv : G.degree v = 1) :
    s(u, v) ∉ w.edges := by
  suffices h : ∀ {a b : V} (p : G.Walk a b), s(u, v) ∈ p.edges →
      (a = u ∨ a = v) ∧ (b = u ∨ b = v) ∧ (Even p.length ↔ a = b) by
    intro hmem
    exact (Nat.not_even_iff_odd.mpr hodd) ((h w hmem).2.2.mpr rfl)
  intro a b p hmem
  induction p with
  | nil => simp at hmem
  | @cons x y d hxy q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · have hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := Sym2.eq_iff.mp hhead.symm
      have hx : x = u ∨ x = v := hpair.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
      have hy : y = u ∨ y = v := hpair.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
      obtain ⟨hd, hpar⟩ := walk_parity_of_adj_deg_one hadj hdu hdv q hy
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]
      refine ⟨hx, hd, ?_⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hd with rfl | rfl <;>
        simp_all [hxy.ne, hxy.ne']
    · obtain ⟨hy, hd, hpar⟩ := ih htail
      have hx : x = u ∨ x = v := by
        rcases hy with rfl | rfl
        · exact Or.inr (eq_of_degree_eq_one_of_adj hdu hxy.symm hadj)
        · exact Or.inl (eq_of_degree_eq_one_of_adj hdv hxy.symm hadj.symm)
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]
      refine ⟨hx, hd, ?_⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hd with rfl | rfl <;>
        simp_all [hxy.ne, hxy.ne']

/-- **Theorem 2.4 (`\label{sec3}`, sorted eigenvalues)**: Let `G` be a finite simple graph and
`M` a real symmetric entrywise nonnegative matrix such that `M u v > 0 ↔ G.Adj u v`. Then `G` is
bipartite if and only if the eigenvalues of `M` are symmetric about the origin. -/
theorem isBipartite_iff_eigenvalues₀_symm_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V ℝ) (hM : M.IsSymm)
    (hnn : ∀ u v, 0 ≤ M u v) (hpos : ∀ u v, 0 < M u v ↔ G.Adj u v) :
    G.IsBipartite ↔
      ∀ i : Fin (Fintype.card V),
        (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (Fin.rev i) =
          -(Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ i := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  constructor
  · rintro ⟨c⟩ i
    refine eigenvalues₀_symm_of_colorable_two c hM (fun u v hc_eq ↦ ?_) i
    have hnadj : ¬ G.Adj u v := fun hadj ↦ c.valid hadj hc_eq
    exact le_antisymm (not_lt.mp fun hp ↦ hnadj ((hpos u v).mp hp)) (hnn u v)
  · intro hsym
    rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
    intro u w; by_contra hnot_even
    have hodd : Odd w.length := Nat.not_even_iff_odd.mp hnot_even
    have htr_zero : (M ^ w.length).trace = 0 := by
      have htr : (M ^ w.length).trace =
          ∑ i : Fin (Fintype.card V), (hH.eigenvalues₀ i) ^ w.length := by
        rw [hH.trace_pow_eq_sum_eigenvalues_pow]
        refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
          _ _ fun i ↦ ?_).symm
        rw [hH.eigenvalues_apply_equivOfCardEq i]; simp
      have hneg_sum : ∑ i : Fin (Fintype.card V), (hH.eigenvalues₀ i) ^ w.length =
          -(∑ i : Fin (Fintype.card V), (hH.eigenvalues₀ i) ^ w.length) := by
        calc ∑ i : Fin (Fintype.card V), (hH.eigenvalues₀ i) ^ w.length
            = ∑ i : Fin (Fintype.card V), (hH.eigenvalues₀ (Fin.rev i)) ^ w.length :=
              (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
          _ = -(∑ i : Fin (Fintype.card V), (hH.eigenvalues₀ i) ^ w.length) := by
              simp [hsym, hodd.neg_pow, Finset.sum_neg_distrib]
      rw [htr]; linarith
    have hdiag_pos : 0 < (M ^ w.length) u u :=
      matrix_pow_apply_pos_of_walk hnn w fun he ↦ (hpos _ _).mpr (w.adj_of_mem_edges he)
    have hdiag_le_tr : (M ^ w.length) u u ≤ (M ^ w.length).trace :=
      Finset.single_le_sum (fun v _ ↦ matrix_pow_nonneg_of_nonneg hnn w.length v v)
        (Finset.mem_univ u)
    linarith

/-- **Theorem 2.4 (characteristic-polynomial root multiset form)**: Under the hypotheses of
Theorem 2.4, `G` is bipartite if and only if `M.charpoly.roots.map Neg.neg = M.charpoly.roots`. -/
theorem isBipartite_iff_roots_charpoly_symm_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V ℝ) (hM : M.IsSymm)
    (hnn : ∀ u v, 0 ≤ M u v) (hpos : ∀ u v, 0 < M u v ↔ G.Adj u v) :
    G.IsBipartite ↔ M.charpoly.roots.map Neg.neg = M.charpoly.roots := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [isBipartite_iff_eigenvalues₀_symm_of_pos G M hM hnn hpos]
  constructor
  · intro hsym
    rw [roots_charpoly_eq_map_eigenvalues₀ hH, Multiset.map_map]
    have hrev : Multiset.map (hH.eigenvalues₀ ∘ Fin.rev) Finset.univ.val =
        Multiset.map hH.eigenvalues₀ Finset.univ.val := by
      rw [← Multiset.map_map]
      congr 1; exact congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
    calc Multiset.map (Neg.neg ∘ hH.eigenvalues₀) Finset.univ.val
        = Multiset.map (hH.eigenvalues₀ ∘ Fin.rev) Finset.univ.val :=
          Multiset.map_congr rfl fun i _ ↦ by simp [hsym i]
      _ = Multiset.map hH.eigenvalues₀ Finset.univ.val := hrev
  · intro hmap
    let a : Fin (Fintype.card V) → ℝ := fun j ↦ -hH.eigenvalues₀ (Fin.rev j)
    have ha_anti : Antitone a := fun _ _ hj ↦
      neg_le_neg (hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hj))
    have ha_map : Multiset.map a Finset.univ.val =
        Multiset.map hH.eigenvalues₀ Finset.univ.val := by
      have h1 : Multiset.map (Neg.neg ∘ hH.eigenvalues₀) Finset.univ.val =
          Multiset.map hH.eigenvalues₀ Finset.univ.val := by
        rw [← Multiset.map_map, ← roots_charpoly_eq_map_eigenvalues₀ hH]; exact hmap
      have hrev : (Finset.univ : Finset (Fin (Fintype.card V))).val.map Fin.rev =
          Finset.univ.val := congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
      calc Multiset.map a Finset.univ.val
          = Multiset.map (Neg.neg ∘ hH.eigenvalues₀) (Finset.univ.val.map Fin.rev) := by
            simp [a, Function.comp_def]
        _ = Multiset.map (Neg.neg ∘ hH.eigenvalues₀) Finset.univ.val := by rw [hrev]
        _ = Multiset.map hH.eigenvalues₀ Finset.univ.val := h1
    have hcard_eq : ∀ t : ℝ, (Finset.univ.filter fun j ↦ a j = t).card =
        (Finset.univ.filter fun j ↦ hH.eigenvalues₀ j = t).card := fun t ↦ by
      have hcnt := congrArg (fun m : Multiset ℝ ↦ m.count t) ha_map
      simp only [Multiset.count_map] at hcnt
      have hfilter_cnt : ∀ (f : Fin (Fintype.card V) → ℝ),
          (Finset.univ.filter fun j ↦ f j = t).card =
            (Multiset.filter (fun j ↦ t = f j) Finset.univ.val).card := fun f ↦ by
        rw [Finset.card_def, Finset.filter_val]
        congr 1; refine Multiset.filter_congr fun j _ ↦ ?_; simp [eq_comm]
      rw [hfilter_cnt a, hfilter_cnt hH.eigenvalues₀]; exact hcnt
    have hle_ind : ∀ (f g : Fin (Fintype.card V) → ℝ), Antitone g →
        (∀ t : ℝ, (Finset.univ.filter fun j ↦ f j = t).card =
          (Finset.univ.filter fun j ↦ g j = t).card) →
        ∀ k, (∀ j < k, f j = g j) → f k ≤ g k := by
      intro f g hg hcnt k hprev
      by_contra hlt; replace hlt : g k < f k := not_le.mp hlt
      have hsub : (Finset.univ.filter fun j ↦ g j = f k) ⊂
          (Finset.univ.filter fun j ↦ f j = f k) := by
        refine ⟨fun j hj ↦ ?_, fun h ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact (hprev j (lt_of_not_ge fun hkj ↦ (hg hkj).not_gt (hj.symm ▸ hlt))).trans hj
        · have hk_mem : k ∈ Finset.univ.filter fun j ↦ g j = f k :=
            h (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
          exact hlt.ne hk_mem
      exact (Finset.card_lt_card hsub).ne (hcnt (f k)).symm
    have heq : ∀ k, a k = hH.eigenvalues₀ k := fun k ↦ by
      induction k using WellFoundedLT.induction with
      | ind k ih =>
        exact le_antisymm (hle_ind a hH.eigenvalues₀ hH.eigenvalues₀_antitone hcard_eq k ih)
          (hle_ind hH.eigenvalues₀ a ha_anti (fun t ↦ (hcard_eq t).symm) k
            fun j hj ↦ (ih j hj).symm)
    intro i; have hi := heq i; dsimp [a] at hi; linarith

/-- **Corollary 2.2 (`\label{bipartite}`)**: A finite simple graph `G` is bipartite if and only
if its $\mathcal{ABS}$ eigenvalues are symmetric about the origin. -/
theorem isBipartite_iff_absEigenvalues_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ i : Fin (Fintype.card V), absEigenvalues G (Fin.rev i) = -absEigenvalues G i := by
  let hH : (absMatrix G).IsHermitian := isHermitian_absMatrix G
  constructor
  · rintro ⟨c⟩ i
    refine eigenvalues₀_symm_of_colorable_two c (isSymm_absMatrix G) (fun u v hc_eq ↦ ?_) i
    have hnadj : ¬ G.Adj u v := fun hadj ↦ c.valid hadj hc_eq
    simp [absMatrix_apply, hnadj]
  · intro hsym
    rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
    intro u w; by_contra hnot_even
    have hodd : Odd w.length := Nat.not_even_iff_odd.mp hnot_even
    have htr_zero : ((absMatrix G) ^ w.length).trace = 0 := by
      have htr : ((absMatrix G) ^ w.length).trace = ∑ v : V, (hH.eigenvalues v) ^ w.length := by
        simpa using hH.trace_pow_eq_sum_eigenvalues_pow w.length
      have hsum_fin : ∑ v : V, (hH.eigenvalues v) ^ w.length =
          ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ w.length := by
        refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
          (fun i ↦ (absEigenvalues G i) ^ w.length)
          (fun v ↦ (hH.eigenvalues v) ^ w.length) fun i ↦ ?_).symm
        exact congrArg (· ^ w.length) (hH.eigenvalues_apply_equivOfCardEq i).symm
      have hneg_sum : ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ w.length =
          -(∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ w.length) := by
        calc ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ w.length
            = ∑ i : Fin (Fintype.card V), (absEigenvalues G (Fin.rev i)) ^ w.length :=
              (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
          _ = ∑ i : Fin (Fintype.card V), (-absEigenvalues G i) ^ w.length := by simp [hsym]
          _ = ∑ i : Fin (Fintype.card V), -((absEigenvalues G i) ^ w.length) := by
              simp [hodd.neg_pow]
          _ = -(∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ w.length) := by
              rw [Finset.sum_neg_distrib]
      rw [htr, hsum_fin]; linarith
    have hnn : ∀ a b : V, 0 ≤ absMatrix G a b := fun a b ↦ by
      simp only [absMatrix_apply]; split_ifs <;> [exact absWeight_nonneg _ _; exact le_rfl]
    have hwalk_step : ∀ {a b : V}, s(a, b) ∈ w.edges → 0 < absMatrix G a b := by
      intro a b he
      have hab : G.Adj a b := w.adj_of_mem_edges he
      have hda := one_le_degree_of_adj hab; have hdb := one_le_degree_of_adj hab.symm
      have hgt2 : 2 < G.degree a + G.degree b := by
        by_contra hle2
        exact not_mem_edges_odd_closed_walk_of_deg_one w hodd hab (by omega) (by omega) he
      simp only [absMatrix_apply, hab, ↓reduceIte]
      exact absWeight_pos (by exact_mod_cast hgt2)
    have hdiag_pos : 0 < ((absMatrix G) ^ w.length) u u :=
      matrix_pow_apply_pos_of_walk hnn w hwalk_step
    have hdiag_le_tr : ((absMatrix G) ^ w.length) u u ≤ ((absMatrix G) ^ w.length).trace := by
      rw [Matrix.trace]
      exact Finset.single_le_sum
        (fun v _ ↦ matrix_pow_nonneg_of_nonneg hnn w.length v v) (Finset.mem_univ u)
    linarith

private lemma adj_iff_of_span_two_rows {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {a₀ b₀ : V} (ha₀ : a₀ ∈ A) (_hb₀ : b₀ ∈ B)
    (hpos_edge : ∀ u v : V, G.Adj u v → 0 < absMatrix G u v)
    (hrow_ne : ∀ x : V, (fun y ↦ absMatrix G x y) ≠ 0)
    (hsupp_A : ∀ x ∈ A, ∀ x' ∈ A, absMatrix G x x' = 0)
    (ha₀b₀ : G.Adj a₀ b₀)
    (hspan : ∀ x : V, (fun y ↦ absMatrix G x y) ∈
      Submodule.span ℝ (Set.range ![(fun y ↦ absMatrix G a₀ y), (fun y ↦ absMatrix G b₀ y)])) :
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b ↔ G.Adj a₀ b := by
  let row : V → (V → ℝ) := fun x y ↦ absMatrix G x y
  intro a ha b hb
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan a)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have heval_a₀ := congrFun hg a₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heval_a₀
  rw [hsupp_A a ha a₀ ha₀, hsupp_A a₀ ha₀ a₀ ha₀, mul_zero, zero_add] at heval_a₀
  have hg1 : g 1 = 0 :=
    (mul_eq_zero.mp heval_a₀).resolve_right (hpos_edge b₀ a₀ ha₀b₀.symm).ne'
  have hrow_a_eq : row a = g 0 • row a₀ := by
    dsimp only [row]; rw [← hg, hg1, zero_smul, add_zero]
  have hg0_ne : g 0 ≠ 0 := fun h0 ↦ hrow_ne a (by change row a = 0; rw [hrow_a_eq, h0, zero_smul])
  have heval_b := congrFun hrow_a_eq b
  simp only [Pi.smul_apply, smul_eq_mul] at heval_b
  constructor
  · intro hab
    have hp : 0 < row a b := hpos_edge a b hab
    rw [heval_b] at hp
    have hne0 : row a₀ b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
    by_contra hnadj; exact hne0 (by simp [row, absMatrix_apply, hnadj])
  · intro ha₀b
    have hne0 : row a b ≠ 0 := by rw [heval_b]; exact mul_ne_zero hg0_ne (hpos_edge a₀ b ha₀b).ne'
    by_contra hnadj; exact hne0 (by simp [row, absMatrix_apply, hnadj])

/-- **Theorem 2.5 (`\label{cbipartite}`)**: A connected bipartite finite simple graph `G` of
order $n > 2$ has exactly three distinct $\mathcal{ABS}$ eigenvalues if and only if
$G \cong K_{n_1, n_2}$ for some $n_1, n_2 \ge 1$ with $n_1 + n_2 = n$. -/
theorem connected_isBipartite_card_absEigenvalueFinset_eq_three_iff
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hbip : G.IsBipartite) (hn : 2 < Fintype.card V) :
    (absEigenvalueFinset G).card = 3 ↔
      ∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ n₁ + n₂ = Fintype.card V ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin n₁) (Fin n₂)) := by
  have : Nonempty V := hconn.nonempty
  set n := Fintype.card V
  constructor
  · intro hcard3
    have hirr := isIrreducible_absMatrix_of_connected_two_lt G hconn hn
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    have hη₀_pos : 0 < absEigenvalues G i₀ := by
      simpa [absSpectralRadius_def, weightedSpectralRadius_def, absEigenvalues_def, i₀] using
        weightedSpectralRadius_pos_of_isIrreducible absWeight_comm hirr
    have hlt_top : ∀ i : Fin n, 0 < i.1 → absEigenvalues G i < absEigenvalues G i₀ := fun i hi ↦ by
      simpa [absSpectralRadius_def, weightedSpectralRadius_def, absEigenvalues_def, i₀] using
        weightedAdjEigenvalues_lt_of_isIrreducible absWeight_comm hirr hi
    have hsym := (isBipartite_iff_absEigenvalues_symm G).mp hbip
    have hlast_eq : absEigenvalues G last = -absEigenvalues G i₀ := by
      have hrev0 : Fin.rev i₀ = last := by ext; simp [i₀, last]
      rw [← hrev0, hsym i₀]
    have hset_eq : absEigenvalueFinset G =
        {absEigenvalues G i₀, absEigenvalues G i₁, -absEigenvalues G i₀} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_absEigenvalueFinset_iff_exists]
        rcases hx with rfl | rfl | rfl
        · exact ⟨i₀, rfl⟩
        · exact ⟨i₁, rfl⟩
        · exact ⟨last, hlast_eq⟩
      · rw [hcard3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · have hrev_i₁ : 0 < (Fin.rev i₁).1 := by simp [i₁]; omega
          have h2 : -absEigenvalues G i₀ < absEigenvalues G i₁ := by
            have := hlt_top (Fin.rev i₁) hrev_i₁; rw [hsym i₁] at this; linarith
          simp [h2.ne']
        · have h1 : absEigenvalues G i₁ < absEigenvalues G i₀ := hlt_top i₁ (by simp [i₁])
          simp [h1.ne', (show absEigenvalues G i₀ ≠ -absEigenvalues G i₀ by linarith)]
    have hmid_zero : ∀ i : Fin n, 0 < i.1 → i.1 < n - 1 → absEigenvalues G i = 0 := by
      have hk_eq_i₁ : ∀ k : Fin n, 0 < k.1 → 0 < (Fin.rev k).1 →
          absEigenvalues G k = absEigenvalues G i₁ := by
        intro k hk0 hrev_k
        have hmem := (mem_absEigenvalueFinset_iff_exists G).mpr ⟨k, rfl⟩
        rw [hset_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hlt1 := hlt_top k hk0
        have hlt2 : -absEigenvalues G i₀ < absEigenvalues G k := by
          have := hlt_top (Fin.rev k) hrev_k; rw [hsym k] at this; linarith
        rcases hmem with h | h | h <;> [linarith; exact h; linarith]
      intro i hi0 _
      have hrev_i : 0 < (Fin.rev i).1 := by simp; omega
      have h1 := hk_eq_i₁ i hi0 hrev_i
      have h2 := hk_eq_i₁ (Fin.rev i) hrev_i (by simpa using hi0)
      rw [hsym i] at h2; linarith
    have hH : (absMatrix G).IsHermitian := isHermitian_absMatrix G
    have hrank : (absMatrix G).rank = 2 := by
      rw [hH.rank_eq_card_non_zero_eigenvalues₀]
      have hsub : {i : Fin n // hH.eigenvalues₀ i ≠ 0} ≃
          ({i₀, last} : Finset (Fin n)) := by
        refine Equiv.ofBijective (fun x ↦ ⟨x.1, ?_⟩)
          ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z : ({i₀, last} : Finset (Fin n)) ↦ z.1) h),
           fun y ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot; push Not at hnot
          have h0 : 0 < x.1.1 := Nat.pos_of_ne_zero fun hz ↦ hnot.1 (Fin.ext hz)
          have hl : x.1.1 < n - 1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt x.1.isLt)
            fun hzl ↦ hnot.2 (Fin.ext hzl)
          exact x.2 (hmid_zero x.1 h0 hl)
        · refine ⟨⟨y.1, ?_⟩, Subtype.ext rfl⟩
          rcases Finset.mem_insert.mp y.2 with hy | hy
          · rw [hy]; exact hη₀_pos.ne'
          · rw [Finset.mem_singleton.mp hy]
            have hlast_h : hH.eigenvalues₀ last = -absEigenvalues G i₀ := hlast_eq
            rw [hlast_h]; linarith
      rw [Fintype.card_congr hsub, Fintype.card_coe, Finset.card_pair]
      intro h0l; have := congrArg Fin.val h0l; simp [i₀, last] at this; omega
    obtain ⟨c⟩ := hbip
    let U := Finset.univ.filter fun v : V ↦ c v = 0
    let W := Finset.univ.filter fun v : V ↦ c v = 1
    have hdisj : Disjoint U W :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by rw [h0] at h1; exact absurd h1 (by decide)
    have hunion : U ∪ W = Finset.univ := by
      ext v; match hv : c v with | 0 => simp [U, W, hv] | 1 => simp [U, W, hv]
    have hhas_nbr : ∀ x : V, ∃ y : V, G.Adj x y := fun x ↦ by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y, hy⟩ := exists_ne x; obtain ⟨q⟩ := hconn x y
      cases q with | nil => exact absurd rfl hy | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨x₀⟩ := hconn.nonempty; obtain ⟨y₀, hx₀y₀⟩ := hhas_nbr x₀
    have hex_UW : ∃ u₀ ∈ U, ∃ w₀ ∈ W, G.Adj u₀ w₀ := by
      have hc := c.valid hx₀y₀
      match hcx : c x₀, hcy : c y₀ with
      | 0, 0 => rw [hcx, hcy] at hc; exact absurd rfl hc
      | 0, 1 => exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩,
          y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩, hx₀y₀⟩
      | 1, 0 => exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩,
          x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩, hx₀y₀.symm⟩
      | 1, 1 => rw [hcx, hcy] at hc; exact absurd rfl hc
    obtain ⟨u₀, hu₀, w₀, hw₀, hu₀w₀⟩ := hex_UW
    let row : V → (V → ℝ) := fun x y ↦ absMatrix G x y
    have hpos_M : ∀ u v : V, G.Adj u v → 0 < absMatrix G u v := fun u v huv ↦ by
      simp only [absMatrix_apply, huv, ↓reduceIte]
      exact absWeight_pos_of_connected_two_lt hconn hn huv
    have hrow_mem : ∀ x : V, row x ∈ LinearMap.range (absMatrix G).mulVecLin := fun x ↦ by
      refine ⟨Pi.single x 1, ?_⟩; ext y
      have hsym_M : absMatrix G y x = absMatrix G x y := by
        simpa using (isSymm_absMatrix G).apply x y
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, row, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym_M]
    have hrow_ne : ∀ x : V, row x ≠ 0 := fun x h0 ↦ by
      obtain ⟨y, hxy⟩ := hhas_nbr x; have hp := hpos_M x y hxy
      have := congrFun h0 y; simp only [Pi.zero_apply] at this; linarith
    have hsupp_U : ∀ u ∈ U, ∀ u' ∈ U, absMatrix G u u' = 0 := fun u hu u' hu' ↦ by
      have hnadj : ¬ G.Adj u u' := fun hadj ↦
        c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hu').2.symm)
      simp [absMatrix_apply, hnadj]
    have hsupp_W : ∀ w ∈ W, ∀ w' ∈ W, absMatrix G w w' = 0 := fun w hw w' hw' ↦ by
      have hnadj : ¬ G.Adj w w' := fun hadj ↦
        c.valid hadj ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hw').2.symm)
      simp [absMatrix_apply, hnadj]
    have hli : LinearIndependent ℝ ![row u₀, row w₀] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have heval_w₀ := congrFun hg w₀; have heval_u₀ := congrFun hg u₀
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval_w₀ heval_u₀
      change g 0 * absMatrix G u₀ w₀ + g 1 * absMatrix G w₀ w₀ = 0 at heval_w₀
      change g 0 * absMatrix G u₀ u₀ + g 1 * absMatrix G w₀ u₀ = 0 at heval_u₀
      rw [hsupp_W w₀ hw₀ w₀ hw₀, mul_zero, add_zero] at heval_w₀
      rw [hsupp_U u₀ hu₀ u₀ hu₀, mul_zero, zero_add] at heval_u₀
      have hg0 : g 0 = 0 := (mul_eq_zero.mp heval_w₀).resolve_right (hpos_M u₀ w₀ hu₀w₀).ne'
      have hg1 : g 1 = 0 := (mul_eq_zero.mp heval_u₀).resolve_right (hpos_M w₀ u₀ hu₀w₀.symm).ne'
      intro i; fin_cases i <;> assumption
    have hspan_eq : Submodule.span ℝ (Set.range ![row u₀, row w₀]) =
        LinearMap.range (absMatrix G).mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> exact hrow_mem _
      · rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hrank.symm
    have hspan_U : ∀ x : V, row x ∈ Submodule.span ℝ (Set.range ![row u₀, row w₀]) := fun x ↦
      hspan_eq.symm ▸ hrow_mem x
    have hspan_W : ∀ x : V, row x ∈ Submodule.span ℝ (Set.range ![row w₀, row u₀]) := fun x ↦ by
      have hrange_eq : Set.range ![row w₀, row u₀] = Set.range ![row u₀, row w₀] := by
        ext v; simp [or_comm]
      rw [hrange_eq]; exact hspan_U x
    have hU_adj := adj_iff_of_span_two_rows hu₀ hw₀ hpos_M hrow_ne hsupp_U hu₀w₀ hspan_U
    have hW_adj := adj_iff_of_span_two_rows hw₀ hu₀ hpos_M hrow_ne hsupp_W hu₀w₀.symm hspan_W
    have hcomplete_UW : ∀ u ∈ U, ∀ w ∈ W, G.Adj u w := by
      intro u hu w hw
      obtain ⟨w', huw'⟩ := hhas_nbr u
      have hw' : w' ∈ W := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ w', ?_⟩
        have hc := c.valid huw'; have h0 := (Finset.mem_filter.mp hu).2
        match hcw' : c w' with
        | 0 => rw [h0, hcw'] at hc; exact absurd rfl hc
        | 1 => rfl
      have hu₀w' := (hU_adj u hu w' hw').mp huw'
      have hw₀u₀ : G.Adj w₀ u₀ := (hW_adj w' hw' u₀ hu₀).mp hu₀w'.symm
      have hwu₀ : G.Adj w u₀ := (hW_adj w hw u₀ hu₀).mpr hw₀u₀
      exact (hU_adj u hu w hw).mpr hwu₀.symm
    refine ⟨U.card, W.card, Finset.one_le_card.mpr ⟨u₀, hu₀⟩,
      Finset.one_le_card.mpr ⟨w₀, hw₀⟩, ?_, ?_⟩
    · rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    · let toV : Fin U.card ⊕ Fin W.card → V
        | .inl i => (U.equivFin.symm i).1
        | .inr j => (W.equivFin.symm j).1
      have hinj : Function.Injective toV := by
        rintro (i₁ | j₁) (i₂ | j₂) h
        · exact congrArg Sum.inl (U.equivFin.symm.injective (Subtype.ext h))
        · change (U.equivFin.symm i₁).1 = (W.equivFin.symm j₂).1 at h
          exact absurd (h ▸ (U.equivFin.symm i₁).2)
            (Finset.disjoint_right.mp hdisj (W.equivFin.symm j₂).2)
        · change (W.equivFin.symm j₁).1 = (U.equivFin.symm i₂).1 at h
          exact absurd (h ▸ (U.equivFin.symm i₂).2)
            (Finset.disjoint_right.mp hdisj (W.equivFin.symm j₁).2)
        · exact congrArg Sum.inr (W.equivFin.symm.injective (Subtype.ext h))
      have hsurj : Function.Surjective toV := fun v ↦ by
        rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ v) with hvU | hvW
        · exact ⟨.inl (U.equivFin ⟨v, hvU⟩), by simp [toV]⟩
        · exact ⟨.inr (W.equivFin ⟨v, hvW⟩), by simp [toV]⟩
      have hbij : Function.Bijective toV := ⟨hinj, hsurj⟩
      refine ⟨⟨(Equiv.ofBijective toV hbij).symm, ?_⟩⟩
      suffices hfwd : ∀ a b : Fin U.card ⊕ Fin W.card,
          (completeBipartiteGraph (Fin U.card) (Fin W.card)).Adj a b ↔ G.Adj (toV a) (toV b) by
        intro x y; obtain ⟨a, rfl⟩ := hsurj x; obtain ⟨b, rfl⟩ := hsurj y
        have ha' : (Equiv.ofBijective toV hbij).symm (toV a) = a := by
          rw [← Equiv.ofBijective_apply toV hbij a, Equiv.symm_apply_apply]
        have hb' : (Equiv.ofBijective toV hbij).symm (toV b) = b := by
          rw [← Equiv.ofBijective_apply toV hbij b, Equiv.symm_apply_apply]
        rw [ha', hb']; exact hfwd a b
      rintro (i₁ | j₁) (i₂ | j₂)
      · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl,
          Bool.false_eq_true, and_false, and_true, or_self, false_iff]
        intro hadj
        exact c.valid hadj ((Finset.mem_filter.mp (U.equivFin.symm i₁).2).2.trans
          (Finset.mem_filter.mp (U.equivFin.symm i₂).2).2.symm)
      · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self,
          Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr, or_false, true_iff]
        exact hcomplete_UW _ (U.equivFin.symm i₁).2 _ (W.equivFin.symm j₂).2
      · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true,
          Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl, or_true, true_iff]
        exact (hcomplete_UW _ (U.equivFin.symm i₂).2 _ (W.equivFin.symm j₁).2).symm
      · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true,
          Sum.isRight_inr, and_true, and_false, or_self, false_iff]
        intro hadj
        exact c.valid hadj ((Finset.mem_filter.mp (W.equivFin.symm j₁).2).2.trans
          (Finset.mem_filter.mp (W.equivFin.symm j₂).2).2.symm)
  · rintro ⟨n₁, n₂, hn₁, hn₂, hsum, ⟨iso⟩⟩
    have hn_sum : 2 < n₁ + n₂ := by omega
    rw [Iso.absEigenvalueFinset_eq iso, absEigenvalueFinset_def,
      roots_charpoly_absMatrix_completeBipartiteGraph hn₁ hn₂]
    let r : ℝ := Real.sqrt
      ((n₁ : ℝ) * (n₂ : ℝ) * (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))
    have hr_pos : 0 < r := by
      have h3 : (3 : ℝ) ≤ (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast (show 3 ≤ n₁ + n₂ by omega)
      exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by exact_mod_cast hn₁) (by exact_mod_cast hn₂))
        (div_pos (by linarith) (by linarith)))
    have hmult_pos : n₁ + n₂ - 2 ≠ 0 := by omega
    rw [Multiset.toFinset_add, Multiset.toFinset_add, Multiset.toFinset_singleton,
      Multiset.toFinset_singleton, Multiset.toFinset_replicate,
      ite_eq_right (fun h ↦ absurd h hmult_pos),
      Finset.singleton_union, Finset.union_singleton,
      Finset.card_insert_of_notMem, Finset.card_pair (show r ≠ -r by linarith)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hr_pos.ne, (neg_ne_zero.mpr hr_pos.ne').symm⟩

end BipartiteCharacterization

end Papers.arxiv_2409_03287
