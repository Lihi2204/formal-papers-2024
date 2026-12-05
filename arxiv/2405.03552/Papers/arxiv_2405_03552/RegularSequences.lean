module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Polynomials whose divisors
   are enumerated by $SL_2(N_0)$", arXiv:2405.03552 (v1), https://arxiv.org/abs/2405.03552v1.
   Original paper copyright (c) 2024 Anton Shakov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Finiteness.Basic
public import Papers.arxiv_2405_03552.Classification
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# $\mathcal{S}$-Sequences, $SL_3(\mathbb{Z})$ Net Matrices, and $2$-Regularity

This module formalizes Section 5 (second half), Section 6, and Abstract (1)--(4) of Anton Shakov,
*Polynomials in $\mathbf{Z}[x]$ whose divisors are enumerated by $SL_2(\mathbf{N}_0)$*
(`arXiv:2405.03552v1`): breadth-first $\mathcal{S}$-sequences, the quadratic net, $SL_3(\mathbb{Z})$
child matrices $L, R$, pair recovery, $4$-way recursions, $2$-regularity, fibers, and primality.

## Main declarations

* **$\mathcal{S}$-sequence & boundary**: `treeSSeqPos`, `treeSSeqNat`, `treeSSeq`, `treeSSeq_zero`,
  `treeSSeq_one`, `treeSSeq_two`, `treeSSeq_three`, `treeSSeqNat_two_pow`,
  `treeSSeqNat_two_pow_succ_sub_one`, `treeSSeq_boundary`.
* **Net, $SL_3(\mathbb{Z})$ matrices & recovery**: `quadratic_net_snd`, `phiPoly_zero_net_snd`,
  `phiPoly_zero_net_init`, `netMatrixL`, `netMatrixR`, `netSwapMatrix`, `netMatrixLSL`,
  `netMatrixRSL`, `det_netMatrixL`, `det_netMatrixR`, `det_netSwapMatrix`, `netSwapMatrix_mul_self`,
  `netSwapMatrix_conj_netMatrixL`, `sVec`, `sVec_phiPoly_zero_one`, `sVec_phiPoly_zero_eq_of_FHat`,
  `netMatrixL_mulVec_sVec`, `netMatrixR_mulVec_sVec`, `sVec_phiPoly_zero_first_three_rows`,
  `sVec_phiPoly_zero_tree_swap_discrepancy`, `treeSSeq_le_two_mul`,
  `FHat_treeEnum_eq_treeSSeqNat`, `FHat_treeEnum_int_coords`.
* **Recursions & $2$-regularity**: `treeSSeq_phiPoly_zero_recursions`,
  `treeSSeqNat_phiPoly_zero_first_fifteen`, `treeSSeq_phiPoly_one_recursions`,
  `treeSSeq_phiPoly_three_recursions`, `treeSSeq_psiPoly_two_init`,
  `treeSSeq_psiPoly_two_recursions`, `treeSSeq_psiPoly_two_one_discrepancy`,
  `isKRegular_treeSSeq_phiPoly_zero`, `isKRegular_treeSSeq_phiPoly_one`,
  `isKRegular_treeSSeq_psiPoly_two`, `isKRegular_treeSSeq_phiPoly_three`,
  `IsEnumerable.isKRegular_treeSSeq`, `IsEnumerable.isKRegular_treeSSeq_shift`,
  `IsEnumerable.exists_linearCombination_treeSSeq`.
* **Fibers, primality & summary**: `IsEnumerable.card_treeSSeqPos_fiber`,
  `card_treeSSeqPos_phiPoly_zero_fiber`, `IsEnumerable.natAbs_eval_prime_iff_fiber_eq`,
  `IsEnumerable.natAbs_eval_prime_iff_forall_interior_snd_ne`,
  `prime_sq_add_one_iff_treeSSeq_fiber`, `treeSSeq_zero_fiber_discrepancy`,
  `enumerable_treeSSeq_summary`.

## Source correspondence

* Abstract (1)--(4) & Section 5: `treeSSeq`,
  `\label{n_components_net}` (`phiPoly_zero_net_snd`), `netMatrixL`, `netMatrixR`,
  `netSwapMatrix_conj_netMatrixL`, `sVec_phiPoly_zero_first_three_rows`,
  `FHat_treeEnum_eq_treeSSeqNat`, `isKRegular_treeSSeq_phiPoly_zero`,
  `IsEnumerable.exists_linearCombination_treeSSeq`.
* Section 6: `enumerable_treeSSeq_summary`,
  `treeSSeq_phiPoly_zero_recursions`, `treeSSeq_phiPoly_one_recursions`,
  `treeSSeq_psiPoly_two_recursions`, `treeSSeq_psiPoly_two_one_discrepancy`,
  `treeSSeq_phiPoly_three_recursions`.

## Formalization Notes

* Section 5 (`arXiv:2405.03552v1`, lines 1735 and 1738): in the 3-row $\Phi_0$ state-vector TikZ
  tree, the two interior row-2 nodes at $k = 5$ (right child of $(1, 2, 3)^T$) and $k = 6$ (left
  child of $(1, 3, 2)^T$) are transposed: $R(1, 2, 3)^T = (3, 8, 5)^T = \mathbf{v}_5$ whereas line
  1735 displays $(3, 5, 8)^T$, and $L(1, 3, 2)^T = (3, 5, 8)^T = \mathbf{v}_6$ whereas line 1738
  displays $(3, 8, 5)^T$ (`sVec_phiPoly_zero_first_three_rows`,
  `sVec_phiPoly_zero_tree_swap_discrepancy`).
* Abstract (3) (`arXiv:2405.03552v1`, line 72), Section 5 (line 1652), and Section 6 (line 1884):
  "$|f(n)|$ is prime $\iff \mathcal{S}^{-1}(\{n\}) = \{2^n, 2^{n+1} - 1\}$" (and interior absence)
  requires $n \ge 1$ (`IsEnumerable.natAbs_eval_prime_iff_fiber_eq`,
  `prime_sq_add_one_iff_treeSSeq_fiber`,
  `IsEnumerable.natAbs_eval_prime_iff_forall_interior_snd_ne`). At $n = 0$,
  $\mathcal{S}_f^{-1}(\{0\}) = \{1\} = \{2^0, 2^{0+1} - 1\}$ and $0$ is absent from the interior,
  while $|f(0)| = 1$ is not prime (`treeSSeq_zero_fiber_discrepancy`).
-/

public section

namespace Computability

/-- A sequence `s : ℕ → R` is `k`-regular over `R` (Allouche--Shallit) if the `R`-submodule of
`ℕ → R` spanned by its `k`-kernel `{n ↦ s (k ^ e * n + r) | r < k ^ e}` is finitely generated. -/
def IsKRegular (R : Type*) [CommRing R] (k : ℕ) (s : ℕ → R) : Prop :=
  (Submodule.span R {g : ℕ → R | ∃ e r : ℕ, r < k ^ e ∧ g = fun n ↦ s (k ^ e * n + r)}).FG

private def cutoffKernel {R : Type*} (k E : ℕ) (s : ℕ → R) : Set (ℕ → R) :=
  {g | ∃ e ≤ E, ∃ r < k ^ e, g = fun n ↦ s (k ^ e * n + r)}

private theorem mem_cutoffKernel {R : Type*} {k E : ℕ} {s : ℕ → R} {g : ℕ → R} :
    g ∈ cutoffKernel k E s ↔ ∃ e ≤ E, ∃ r < k ^ e, g = fun n ↦ s (k ^ e * n + r) :=
  Iff.rfl

private theorem cutoffKernel_finite {R : Type*} (k E : ℕ) (s : ℕ → R) :
    (cutoffKernel k E s).Finite := by
  let idx : Finset (Σ _ : ℕ, ℕ) := (Finset.range (E + 1)).sigma fun e ↦ Finset.range (k ^ e)
  refine (idx.finite_toSet.image fun p n ↦ s (k ^ p.1 * n + p.2)).subset ?_
  rintro g ⟨e, he, r, hr, rfl⟩
  exact ⟨⟨e, r⟩, by simp [idx, he, hr], rfl⟩

private theorem isKRegular_of_oneStep_cutoff {R : Type*} [CommRing R] {k E : ℕ} {s : ℕ → R}
    (hstep : ∀ r < k ^ (E + 1),
      (fun n ↦ s (k ^ (E + 1) * n + r)) ∈ Submodule.span R (cutoffKernel k E s)) :
    IsKRegular R k s := by
  let M : Submodule R (ℕ → R) := Submodule.span R (cutoffKernel k E s)
  have hclosed : ∀ d < k, ∀ g ∈ M, (fun n ↦ g (k * n + d)) ∈ M := by
    intro d hd
    let L : (ℕ → R) →ₗ[R] (ℕ → R) :=
      { toFun := fun g n ↦ g (k * n + d)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle : M ≤ M.comap L := Submodule.span_le.mpr fun g hg ↦ by
      rcases hg with ⟨f, hf, b, hb, rfl⟩
      have hr : k ^ f * d + b < k ^ (f + 1) := by
        calc k ^ f * d + b < k ^ f * (d + 1) := by rw [mul_add_one]; omega
          _ ≤ k ^ f * k := Nat.mul_le_mul_left _ hd
          _ = k ^ (f + 1) := (pow_succ k f).symm
      have heq : L (fun n ↦ s (k ^ f * n + b)) = fun n ↦ s (k ^ (f + 1) * n + (k ^ f * d + b)) :=
        funext fun n ↦ congrArg s (by rw [pow_succ]; ring)
      change L (fun n ↦ s (k ^ f * n + b)) ∈ M
      rw [heq]
      by_cases hlt : f < E
      · exact Submodule.subset_span ⟨f + 1, by omega, k ^ f * d + b, hr, rfl⟩
      · have hfE : f = E := by omega
        subst hfE
        exact hstep _ hr
    exact fun g hg ↦ hle hg
  have hker : ∀ e r, r < k ^ e → (fun n ↦ s (k ^ e * n + r)) ∈ M := by
    intro e
    induction e with
    | zero =>
      intro r hr
      exact Submodule.subset_span ⟨0, Nat.zero_le E, r, hr, rfl⟩
    | succ e ih =>
      intro r hr
      have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
      have hke : 0 < k ^ e := pow_pos hk e
      have hd : r / k ^ e < k := by
        rw [Nat.div_lt_iff_lt_mul hke, mul_comm, ← pow_succ]
        exact hr
      have hb : r % k ^ e < k ^ e := Nat.mod_lt r hke
      have heq : (fun n ↦ s (k ^ (e + 1) * n + r)) =
          fun n ↦ (fun m ↦ s (k ^ e * m + r % k ^ e)) (k * n + r / k ^ e) := by
        funext n
        congr 1
        have hdm : k ^ e * (r / k ^ e) + r % k ^ e = r := Nat.div_add_mod r (k ^ e)
        rw [pow_succ]
        linarith
      rw [heq]
      exact hclosed (r / k ^ e) hd _ (ih (r % k ^ e) hb)
  have hspan : Submodule.span R
      {g : ℕ → R | ∃ e r : ℕ, r < k ^ e ∧ g = fun n ↦ s (k ^ e * n + r)} = M := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro g ⟨e, r, hr, rfl⟩
      exact hker e r hr
    · rintro g ⟨e, _, r, hr, rfl⟩
      exact ⟨e, r, hr, rfl⟩
  rw [IsKRegular, hspan]
  exact ⟨(cutoffKernel_finite k E s).toFinset, by simp [M]⟩

private theorem IsKRegular.comp_add_one {R : Type*} [CommRing R] [IsNoetherianRing R] {k : ℕ}
    {s : ℕ → R} (hs : IsKRegular R k s) :
    IsKRegular R k (fun n ↦ s (n + 1)) := by
  let M : Submodule R (ℕ → R) :=
    Submodule.span R {g : ℕ → R | ∃ e r : ℕ, r < k ^ e ∧ g = fun n ↦ s (k ^ e * n + r)}
  let T : (ℕ → R) →ₗ[R] (ℕ → R) :=
    { toFun := fun g n ↦ g (n + 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let N : Submodule R (ℕ → R) := M ⊔ M.map T
  have hN_fg : N.FG := hs.sup (hs.map T)
  have : IsNoetherian R N := isNoetherian_of_fg_of_noetherian N hN_fg
  let K : Submodule R (ℕ → R) :=
    Submodule.span R {g : ℕ → R | ∃ e r : ℕ, r < k ^ e ∧ g = fun n ↦ s (k ^ e * n + r + 1)}
  have hK_le : K ≤ N := Submodule.span_le.mpr fun g hg ↦ by
    rcases hg with ⟨e, r, hr, rfl⟩
    by_cases hr1 : r + 1 < k ^ e
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨e, r + 1, hr1, rfl⟩)
    · have hreq : r + 1 = k ^ e := by omega
      refine Submodule.mem_sup_right ⟨fun m ↦ s (k ^ e * m + 0),
        Submodule.subset_span ⟨e, 0, by omega, rfl⟩, ?_⟩
      funext n
      change s (k ^ e * (n + 1) + 0) = s (k ^ e * n + r + 1)
      congr 1
      rw [mul_add_one, add_zero, add_assoc, hreq]
  have hsub_fg : (K.comap N.subtype).FG := IsNoetherian.noetherian _
  have hmap_eq : (K.comap N.subtype).map N.subtype = K := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hK_le]
  rw [IsKRegular]
  change K.FG
  rw [← hmap_eq]
  exact hsub_fg.map N.subtype

private theorem isKRegular_iff_exists_linearCombination {R : Type*} [CommRing R] {k : ℕ}
    {s : ℕ → R} :
    IsKRegular R k s ↔
      ∃ E : ℕ, ∀ e > E, ∀ r < k ^ e, ∃ (m : ℕ) (c : Fin m → R) (d b : Fin m → ℕ),
        (∀ i, d i ≤ E) ∧ (∀ i, b i < k ^ d i) ∧
          ∀ n, s (k ^ e * n + r) = ∑ i, c i * s (k ^ d i * n + b i) := by
  classical
  let ker : Set (ℕ → R) := {g | ∃ e r : ℕ, r < k ^ e ∧ g = fun n ↦ s (k ^ e * n + r)}
  constructor
  · rintro ⟨S, hS⟩
    have hmem : ∀ x ∈ S, ∃ T : Finset (ℕ → R), (T : Set (ℕ → R)) ⊆ ker ∧
        x ∈ Submodule.span R (T : Set (ℕ → R)) := fun x hx ↦ by
      rcases Submodule.mem_span_iff_exists_finset_subset.mp (hS ▸ Submodule.subset_span hx) with
        ⟨f, T, hT_sub, _, hsum⟩
      exact ⟨T, hT_sub, hsum ▸ Submodule.sum_mem _ fun y hy ↦
        Submodule.smul_mem _ (f y) (Submodule.subset_span hy)⟩
    choose T hT_sub hT_mem using hmem
    let U : Finset (ℕ → R) := S.attach.biUnion fun x ↦ T x.1 x.2
    have hU_sub : (U : Set (ℕ → R)) ⊆ ker := by
      intro g hg
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hg) with ⟨x, _, hgx⟩
      exact hT_sub x.1 x.2 (Finset.mem_coe.mpr hgx)
    have hker_le : Submodule.span R ker ≤ Submodule.span R (U : Set (ℕ → R)) := by
      rw [← hS]
      refine Submodule.span_le.mpr fun x hx ↦ Submodule.span_mono ?_ (hT_mem x hx)
      intro g hg
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach S _,
        Finset.mem_coe.mp hg⟩)
    have hU_rep : ∀ g ∈ U, ∃ d b : ℕ, b < k ^ d ∧ g = fun n ↦ s (k ^ d * n + b) :=
      fun g hg ↦ hU_sub hg
    choose dU bU hbU hgU using hU_rep
    let E : ℕ := U.attach.sup fun g ↦ dU g.1 g.2
    refine ⟨E, fun e _ r hr ↦ ?_⟩
    have hmemU : (fun n ↦ s (k ^ e * n + r)) ∈ Submodule.span R (U : Set (ℕ → R)) :=
      hker_le (Submodule.subset_span ⟨e, r, hr, rfl⟩)
    rcases (Submodule.mem_span_finset (s := U)).mp hmemU with ⟨f, _, hf⟩
    let eqv : Fin U.card ≃ {g // g ∈ U} := (Finset.equivFinOfCardEq rfl).symm
    refine ⟨U.card, fun i ↦ f (eqv i).1, fun i ↦ dU (eqv i).1 (eqv i).2,
      fun i ↦ bU (eqv i).1 (eqv i).2, ?_, fun i ↦ hbU _ _, fun n ↦ ?_⟩
    · intro i
      exact Finset.le_sup (f := fun g : {g // g ∈ U} ↦ dU g.1 g.2) (Finset.mem_attach U (eqv i))
    · have hfn := congrFun hf.symm n
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hfn
      rw [hfn, ← Finset.sum_attach U fun g ↦ f g * g n]
      refine (Fintype.sum_equiv eqv _ _ fun i ↦ ?_).symm
      exact congrArg (f (eqv i).1 * ·) (congrFun (hgU (eqv i).1 (eqv i).2) n).symm
  · rintro ⟨E, hE⟩
    refine isKRegular_of_oneStep_cutoff (E := E) fun r hr ↦ ?_
    rcases hE (E + 1) (Nat.lt_succ_self E) r hr with ⟨m, c, d, b, hd, hb, heq⟩
    have hfun : (fun n ↦ s (k ^ (E + 1) * n + r)) =
        ∑ i : Fin m, c i • (fun n ↦ s (k ^ d i * n + b i)) := by
      funext n
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact heq n
    rw [hfun]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨d i, hd i, b i, hb i, rfl⟩)

end Computability

namespace Papers.arxiv_2405_03552

open PaperLib Matrix SpecialLinearNat Polynomial

section SSequenceAndBoundary

/-- Positive-indexed breadth-first second-component sequence $\mathcal{S}_f(k)$ ($k \ge 1$). -/
noncomputable def treeSSeqPos (f : ℤ[X]) (k : {k : ℕ // 1 ≤ k}) : ℕ := (FHat f (treeEnum k)).2

/-- Natural-valued $\mathcal{S}$-sequence extended by `0 ↦ 0` on `ℕ`. -/
noncomputable def treeSSeqNat (f : ℤ[X]) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (FHat f (treeEnum ⟨k + 1, by omega⟩)).2

@[simp, grind =] theorem treeSSeqNat_zero (f : ℤ[X]) : treeSSeqNat f 0 = 0 := by rfl

/-- Unfolding of `treeSSeqNat` at any positive index `1 ≤ k`. -/
theorem treeSSeqNat_of_pos (f : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) :
    treeSSeqNat f k = (FHat f (treeEnum ⟨k, hk⟩)).2 := by
  cases k with | zero => omega | succ k => rfl

/-- Integer-valued $\mathcal{S}$-sequence $\mathcal{S}_f : \mathbb{N} \to \mathbb{Z}$. -/
noncomputable def treeSSeq (f : ℤ[X]) (k : ℕ) : ℤ := (treeSSeqNat f k : ℤ)

/-- Definitional unfolding of `treeSSeq`. -/
theorem treeSSeq_def (f : ℤ[X]) (k : ℕ) : treeSSeq f k = (treeSSeqNat f k : ℤ) := by rfl

private lemma treeSSeq_neg (f : ℤ[X]) (k : ℕ) : treeSSeq (-f) k = treeSSeq f k := by
  rcases k with _ | k; · rfl
  rw [treeSSeq_def, treeSSeq_def, treeSSeqNat_of_pos _ (by omega),
    treeSSeqNat_of_pos _ (by omega), FHat_neg_apply]

@[simp, grind =] theorem treeSSeq_zero (f : ℤ[X]) : treeSSeq f 0 = 0 := by rfl

@[simp, grind =] theorem treeSSeq_one (f : ℤ[X]) : treeSSeq f 1 = 0 := by
  rw [treeSSeq_def, treeSSeqNat_of_pos f le_rfl, treeEnum_mk_one, FHat_one]; rfl

@[simp, grind =] theorem treeSSeq_two (f : ℤ[X]) : treeSSeq f 2 = 1 := by
  have h2 : (⟨2, by omega⟩ : {k : ℕ // 1 ≤ k}) = (2 : ℕ+) := rfl
  rw [treeSSeq_def, treeSSeqNat_of_pos f (by omega), h2, treeEnum_two, FHat_genS]; rfl

/-- When `|f(0)| = 1`, `treeSSeq f 3 = 1` (`\mathcal{S}(3) = 1`). -/
theorem treeSSeq_three {f : ℤ[X]} (hf0 : (f.eval 0).natAbs = 1) : treeSSeq f 3 = 1 := by
  have h3 : (⟨3, by omega⟩ : {k : ℕ // 1 ≤ k}) = (3 : ℕ+) := rfl
  rw [treeSSeq_def, treeSSeqNat_of_pos f (by omega), h3, treeEnum_three,
    show (genT : SpecialLinearNat) = genT * 1 from (mul_one genT).symm, FHat_genT_mul, FHat_one,
    tBar_snd]; simp [hf0]

/-- Left boundary spine: `treeSSeqNat f (2 ^ n) = n` for every `f : ℤ[X]` and `n : ℕ`. -/
theorem treeSSeqNat_two_pow (f : ℤ[X]) (n : ℕ) : treeSSeqNat f (2 ^ n) = n := by
  rw [treeSSeqNat_of_pos f Nat.one_le_two_pow, treeEnum_two_pow, FHat_genS_pow]

/-- Right boundary spine: `treeSSeqNat f (2 ^ (n + 1) - 1) = n` when `f` is nonvanishing on `ℕ`
and `|f(0)| = 1`. -/
theorem treeSSeqNat_two_pow_succ_sub_one {f : ℤ[X]} (hf : ∀ m : ℕ, f.eval (m : ℤ) ≠ 0)
    (hf0 : (f.eval 0).natAbs = 1) (n : ℕ) : treeSSeqNat f (2 ^ (n + 1) - 1) = n := by
  have hpos : 1 ≤ 2 ^ (n + 1) - 1 := by have := @Nat.one_le_two_pow n; rw [pow_succ']; omega
  rw [treeSSeqNat_of_pos f hpos, treeEnum_two_pow_succ_sub_one n hpos, FHat_genT_pow hf hf0]

/-- Combined left and right boundary identity (Abstract (1) and Section 5 Remark). -/
theorem treeSSeq_boundary {f : ℤ[X]} (hf : ∀ m : ℕ, f.eval (m : ℤ) ≠ 0)
    (hf0 : (f.eval 0).natAbs = 1) (n : ℕ) :
    treeSSeq f (2 ^ n) = (n : ℤ) ∧ treeSSeq f (2 ^ (n + 1) - 1) = (n : ℤ) :=
  ⟨by rw [treeSSeq_def, treeSSeqNat_two_pow],
   by rw [treeSSeq_def, treeSSeqNat_two_pow_succ_sub_one hf hf0]⟩

private lemma FHat_snd_pos_of_ne_one {f : ℤ[X]} (hf : ∀ m : ℕ, f.eval (m : ℤ) ≠ 0)
    {A : SpecialLinearNat} (hA : A ≠ 1) : 1 ≤ (FHat f A).2 := by
  rcases left_factor_uniqueness hA with ⟨⟨B, rfl⟩, _⟩ | ⟨⟨B, rfl⟩, _⟩
  · rw [FHat_genS_mul, sBar_snd]
    have := Nat.pos_of_ne_zero (fst_ne_zero_of_mem_divisorPairs (FHat_mem_divisorPairs hf B) (hf _))
    omega
  · rw [FHat_genT_mul, tBar_snd]
    have hc := Nat.pos_of_ne_zero (cBar_fst_ne_zero (FHat_mem_divisorPairs hf B) (hf _))
    rw [cBar_fst] at hc; omega

private lemma treeSSeq_two_mul_eq (f : ℤ[X]) {m : ℕ} (hm : 1 ≤ m) :
    treeSSeq f (2 * m) = ((sBar (FHat f (treeEnum ⟨m, hm⟩))).2 : ℤ) := by
  rw [treeSSeq_def, treeSSeqNat_of_pos f (by omega), treeEnum_two_mul (by omega), FHat_genS_mul]

private lemma treeSSeq_two_mul_add_one_eq (f : ℤ[X]) {m : ℕ} (hm : 1 ≤ m) :
    treeSSeq f (2 * m + 1) = ((tBar f (FHat f (treeEnum ⟨m, hm⟩))).2 : ℤ) := by
  rw [treeSSeq_def, treeSSeqNat_of_pos f (by omega), treeEnum_two_mul_add_one hm (by omega),
    FHat_genT_mul]

end SSequenceAndBoundary

section QuadraticNetAndMatrices

private lemma cBar_sBar_fst_quadratic {f : ℤ[X]} {β : ℕ} {c₀ : ℤ}
    (heval : ∀ x : ℤ, f.eval x = x ^ 2 + (β : ℤ) * x + c₀)
    {p : ℕ × ℕ} (hp : p ∈ divisorPairs f) (hf_pos : 0 < f.eval (p.2 : ℤ)) :
    (cBar f (sBar p)).1 = (cBar f p).1 + p.1 + 2 * p.2 + β := by
  rcases p with ⟨m, n⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fst_ne_zero_of_mem_divisorPairs hp (ne_of_gt hf_pos))
  have hmul : (m : ℤ) * ((cBar f (m, n)).1 : ℤ) = (n : ℤ) ^ 2 + (β : ℤ) * (n : ℤ) + c₀ := by
    have hz := congrArg (Nat.cast : ℕ → ℤ) (mul_cBar_fst_eq hp)
    rwa [Nat.cast_mul, Int.natAbs_of_nonneg hf_pos.le, heval] at hz
  have hz : f.eval ((m + n : ℕ) : ℤ) = ((m * ((cBar f (m, n)).1 + m + 2 * n + β) : ℕ) : ℤ) := by
    rw [heval]; push_cast
    have : ((m : ℤ) + n) ^ 2 + (β : ℤ) * (m + n) - m * ((cBar f (m, n)).1 + m + 2 * n + β) =
        (n : ℤ) ^ 2 + β * n - m * (cBar f (m, n)).1 := by ring
    linarith
  rw [sBar_mk, cBar_mk, hz, Int.natAbs_natCast, Nat.mul_div_right _ hm_pos]

/-- **Generalized Two-Level Quadratic Net**: for `f(x) = x ^ 2 + β * x + c₀` (`β : ℕ`) and
`p ∈ divisorPairs f` with `0 < f.eval p.2`, the four grandchildren of `p` have second components
`2 * b - a`, `2 * b + c + β`, `2 * c + b + β`, and `2 * c - a`. -/
theorem quadratic_net_snd {f : ℤ[X]} {β : ℕ} {c₀ : ℤ}
    (heval : ∀ x : ℤ, f.eval x = x ^ 2 + (β : ℤ) * x + c₀)
    {p : ℕ × ℕ} (hp : p ∈ divisorPairs f) (hf_pos : 0 < f.eval (p.2 : ℤ)) :
    ((sBar (sBar p)).2 : ℤ) = 2 * ((sBar p).2 : ℤ) - (p.2 : ℤ) ∧
      ((tBar f (sBar p)).2 : ℤ) = 2 * ((sBar p).2 : ℤ) + ((tBar f p).2 : ℤ) + (β : ℤ) ∧
      ((sBar (tBar f p)).2 : ℤ) = 2 * ((tBar f p).2 : ℤ) + ((sBar p).2 : ℤ) + (β : ℤ) ∧
      ((tBar f (tBar f p)).2 : ℤ) = 2 * ((tBar f p).2 : ℤ) - (p.2 : ℤ) := by
  have hc_mem := cBar_mem_divisorPairs hp (fst_ne_zero_of_mem_divisorPairs hp (ne_of_gt hf_pos))
  have hcs_fst := cBar_sBar_fst_quadratic heval hp hf_pos
  have ht_fst : (tBar f p).1 = p.1 + (cBar f p).1 + 2 * p.2 + β := by
    rw [tBar_def, cBar_sBar_fst_quadratic heval hc_mem (by rwa [cBar_snd]),
      cBar_cBar_eq hp (ne_of_gt hf_pos), cBar_snd]
  have hs_c_ne : f.eval ((sBar (cBar f p)).2 : ℤ) ≠ 0 := by
    rw [sBar_snd, cBar_snd]
    have hle : f.eval (p.2 : ℤ) ≤ f.eval (((cBar f p).1 + p.2 : ℕ) : ℤ) := by
      rw [heval, heval]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℤ) β, Nat.cast_nonneg (α := ℤ) p.2,
        Nat.cast_nonneg (α := ℤ) (cBar f p).1]
    linarith
  have htt_snd : (tBar f (tBar f p)).2 = 2 * (cBar f p).1 + p.2 := by
    conv_lhs => rw [tBar_def, tBar_def]
    rw [cBar_cBar_eq (sBar_mem_divisorPairs hc_mem) hs_c_ne, sBar_mk, sBar_mk, cBar_snd, cBar_snd]
    omega
  have ht_snd : (tBar f p).2 = (cBar f p).1 + p.2 := by rw [tBar_snd, ← cBar_fst]
  exact ⟨by rw [sBar_snd, sBar_fst, sBar_snd]; push_cast; ring,
    by rw [tBar_snd, ← cBar_fst, hcs_fst, ht_snd, sBar_snd]; push_cast; ring,
    by rw [sBar_snd, ht_fst, ht_snd, sBar_snd]; push_cast; ring,
    by rw [htt_snd, ht_snd]; push_cast; ring⟩

/-- **Proposition** (`\label{n_components_net}`, Section 5): two-level net generating the second
components of $\Phi_0$. -/
theorem phiPoly_zero_net_snd {p : ℕ × ℕ} (hp : p ∈ divisorPairs (phiPoly 0)) :
    ((sBar (sBar p)).2 : ℤ) = 2 * ((sBar p).2 : ℤ) - (p.2 : ℤ) ∧
      ((tBar (phiPoly 0) (sBar p)).2 : ℤ) = 2 * ((sBar p).2 : ℤ) + ((tBar (phiPoly 0) p).2 : ℤ) ∧
      ((sBar (tBar (phiPoly 0) p)).2 : ℤ) = 2 * ((tBar (phiPoly 0) p).2 : ℤ) + ((sBar p).2 : ℤ) ∧
      ((tBar (phiPoly 0) (tBar (phiPoly 0) p)).2 : ℤ) =
        2 * ((tBar (phiPoly 0) p).2 : ℤ) - (p.2 : ℤ) := by
  simpa using quadratic_net_snd (β := 0) (c₀ := 1) (fun x ↦ by simp) hp
    (phiPoly_eval_pos_of_nonneg le_rfl p.2)

/-- Initial triple `(a, b, c) = (0, 1, 1)` at `(1, 0)` (Section 5). -/
theorem phiPoly_zero_net_init :
    ((1, 0).2, (sBar (1, 0)).2, (tBar (phiPoly 0) (1, 0)).2) = (0, 1, 1) := by simp

/-- Left-child net matrix `L = ![![0, 1, 0], ![-1, 2, 0], ![0, 2, 1]]` (Section 5). -/
def netMatrixL : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![0, 1, 0], ![-1, 2, 0], ![0, 2, 1]]

/-- Right-child net matrix `R = ![![0, 0, 1], ![0, 1, 2], ![-1, 0, 2]]` (Section 5). -/
def netMatrixR : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![0, 0, 1], ![0, 1, 2], ![-1, 0, 2]]

/-- Swap matrix `![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]` (Section 5 Remark). -/
def netSwapMatrix : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

/-- Action of `netMatrixL` on `![a, b, c]` (Section 5). -/
theorem netMatrixL_mulVec (a b c : ℤ) :
    netMatrixL.mulVec ![a, b, c] = ![b, 2 * b - a, 2 * b + c] := by
  ext i; fin_cases i <;> simp [netMatrixL, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Action of `netMatrixR` on `![a, b, c]` (Section 5). -/
theorem netMatrixR_mulVec (a b c : ℤ) :
    netMatrixR.mulVec ![a, b, c] = ![c, 2 * c + b, 2 * c - a] := by
  ext i; fin_cases i <;> simp [netMatrixR, mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · ring

/-- `netMatrixL` has determinant `1` (Section 5 Remark). -/
theorem det_netMatrixL : netMatrixL.det = 1 := by simp [netMatrixL, det_fin_three]

/-- `netMatrixR` has determinant `1` (Section 5 Remark). -/
theorem det_netMatrixR : netMatrixR.det = 1 := by simp [netMatrixR, det_fin_three]

/-- `netMatrixL` bundled in $SL_3(\mathbb{Z})$. -/
def netMatrixLSL : SpecialLinearGroup (Fin 3) ℤ := ⟨netMatrixL, det_netMatrixL⟩

/-- `netMatrixR` bundled in $SL_3(\mathbb{Z})$. -/
def netMatrixRSL : SpecialLinearGroup (Fin 3) ℤ := ⟨netMatrixR, det_netMatrixR⟩

/-- `netSwapMatrix` has determinant `-1` (Section 5 Remark). -/
theorem det_netSwapMatrix : netSwapMatrix.det = -1 := by simp [netSwapMatrix, det_fin_three]

/-- `netSwapMatrix` is an involution (`netSwapMatrix * netSwapMatrix = 1`). -/
theorem netSwapMatrix_mul_self : netSwapMatrix * netSwapMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [netSwapMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- Mutual conjugacy `netSwapMatrix * netMatrixL * netSwapMatrix = netMatrixR` (Section 5). -/
theorem netSwapMatrix_conj_netMatrixL :
    netSwapMatrix * netMatrixL * netSwapMatrix = netMatrixR := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [netSwapMatrix, netMatrixL, netMatrixR, Matrix.mul_apply, Fin.sum_univ_three]

/-- State vector `(S_f(k), S_f(2k), S_f(2k+1))^T` (Section 5). -/
noncomputable def sVec (f : ℤ[X]) (k : ℕ) : Fin 3 → ℤ :=
  ![treeSSeq f k, treeSSeq f (2 * k), treeSSeq f (2 * k + 1)]

/-- Definitional unfolding of `sVec`. -/
theorem sVec_def (f : ℤ[X]) (k : ℕ) :
    sVec f k = ![treeSSeq f k, treeSSeq f (2 * k), treeSSeq f (2 * k + 1)] := by rfl

/-- Initial vector `sVec (phiPoly 0) 1 = ![0, 1, 1]` (Section 5). -/
theorem sVec_phiPoly_zero_one : sVec (phiPoly 0) 1 = ![0, 1, 1] := by
  rw [sVec_def, mul_one, treeSSeq_one, treeSSeq_two, treeSSeq_three (by simp)]

/-- Explicit divisor-pair formula `(n, n + m, n + (n^2 + 1) / m)` for `sVec (phiPoly 0) k.1`. -/
theorem sVec_phiPoly_zero_eq_of_FHat (k : {k : ℕ // 1 ≤ k}) :
    sVec (phiPoly 0) k.1 = ![((FHat (phiPoly 0) (treeEnum k)).2 : ℤ),
      ((FHat (phiPoly 0) (treeEnum k)).2 + (FHat (phiPoly 0) (treeEnum k)).1 : ℤ),
      ((FHat (phiPoly 0) (treeEnum k)).2 +
        (((FHat (phiPoly 0) (treeEnum k)).2 ^ 2 + 1) /
          (FHat (phiPoly 0) (treeEnum k)).1) : ℤ)] := by
  set p := FHat (phiPoly 0) (treeEnum k)
  have habs : ((phiPoly 0).eval (p.2 : ℤ)).natAbs = p.2 ^ 2 + 1 := by
    rw [show (phiPoly 0).eval (p.2 : ℤ) = ((p.2 ^ 2 + 1 : ℕ) : ℤ) by simp, Int.natAbs_natCast]
  ext i; fin_cases i
  · simp [sVec_def, treeSSeq_def, treeSSeqNat_of_pos _ k.2, p]
  · rw [sVec_def]; dsimp; rw [treeSSeq_two_mul_eq _ k.2, sBar_snd]; push_cast; ring
  · rw [sVec_def]; dsimp; rw [treeSSeq_two_mul_add_one_eq _ k.2, tBar_snd, habs]; push_cast; ring

/-- Monotonicity `treeSSeq f k ≤ treeSSeq f (2 * k)` for every `f : ℤ[X]` and `k : ℕ`. -/
theorem treeSSeq_le_two_mul (f : ℤ[X]) (k : ℕ) : treeSSeq f k ≤ treeSSeq f (2 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  rw [treeSSeq_two_mul_eq f hk, treeSSeq_def, treeSSeqNat_of_pos f hk, sBar_snd]
  exact_mod_cast Nat.le_add_left _ _

/-- **Row-by-row divisor-pair recovery** (Sections 5 and 6): the `k`-th divisor pair on the
breadth-first tree equals `(S(2k) - S(k), S(k))`. -/
theorem FHat_treeEnum_eq_treeSSeqNat (f : ℤ[X]) (k : {k : ℕ // 1 ≤ k}) :
    FHat f (treeEnum k) = (treeSSeqNat f (2 * k.1) - treeSSeqNat f k.1, treeSSeqNat f k.1) := by
  have hk2 : 1 ≤ 2 * k.1 := by have := k.2; omega
  have h2k : treeSSeqNat f (2 * k.1) = (FHat f (treeEnum k)).1 + (FHat f (treeEnum k)).2 := by
    rw [treeSSeqNat_of_pos f hk2, treeEnum_two_mul hk2, FHat_genS_mul, sBar_snd]
  ext; · rw [h2k, treeSSeqNat_of_pos f k.2, Nat.add_sub_cancel]
  · exact (treeSSeqNat_of_pos f k.2).symm

/-- Integer-coordinate pair recovery: `((FHat f (treeEnum k)).1 : ℤ) = S(2k) - S(k)` and
`((FHat f (treeEnum k)).2 : ℤ) = S(k)`. -/
theorem FHat_treeEnum_int_coords (f : ℤ[X]) (k : {k : ℕ // 1 ≤ k}) :
    ((FHat f (treeEnum k)).1 : ℤ) = treeSSeq f (2 * k.1) - treeSSeq f k.1 ∧
      ((FHat f (treeEnum k)).2 : ℤ) = treeSSeq f k.1 := by
  have hle : treeSSeqNat f k.1 ≤ treeSSeqNat f (2 * k.1) :=
    Int.ofNat_le.mp (by rw [← treeSSeq_def, ← treeSSeq_def]; exact treeSSeq_le_two_mul f k.1)
  have hp := FHat_treeEnum_eq_treeSSeqNat f k
  exact ⟨by rw [congrArg Prod.fst hp, treeSSeq_def, treeSSeq_def, Nat.cast_sub hle],
    by rw [congrArg Prod.snd hp, treeSSeq_def]⟩

end QuadraticNetAndMatrices

section RecursionsAndRegularity

private lemma treeSSeq_four_way_of_quadratic {f : ℤ[X]} {β : ℕ} {c₀ : ℤ}
    (heval : ∀ x : ℤ, f.eval x = x ^ 2 + (β : ℤ) * x + c₀)
    (hf : ∀ m : ℕ, f.eval (m : ℤ) ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hf_pos : 0 < f.eval ((FHat f (treeEnum ⟨k, hk⟩)).2 : ℤ)) :
    treeSSeq f (4 * k) = 2 * treeSSeq f (2 * k) - treeSSeq f k ∧
      treeSSeq f (4 * k + 1) = 2 * treeSSeq f (2 * k) + treeSSeq f (2 * k + 1) + (β : ℤ) ∧
      treeSSeq f (4 * k + 2) = 2 * treeSSeq f (2 * k + 1) + treeSSeq f (2 * k) + (β : ℤ) ∧
      treeSSeq f (4 * k + 3) = 2 * treeSSeq f (2 * k + 1) - treeSSeq f k := by
  set A := treeEnum ⟨k, hk⟩
  obtain ⟨h0, h1, h2, h3⟩ := quadratic_net_snd heval (FHat_mem_divisorPairs hf A) hf_pos
  have hk2 : 1 ≤ 2 * k := by omega
  have hk21 : 1 ≤ 2 * k + 1 := by omega
  have hs_k : treeSSeq f k = ((FHat f A).2 : ℤ) := by rw [treeSSeq_def, treeSSeqNat_of_pos f hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 4 * k = 2 * (2 * k) by ring, treeSSeq_two_mul_eq f hk2, treeEnum_two_mul hk2,
      FHat_genS_mul, treeSSeq_two_mul_eq f hk, hs_k, h0]
  · rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, treeSSeq_two_mul_add_one_eq f hk2,
      treeEnum_two_mul hk2, FHat_genS_mul, treeSSeq_two_mul_eq f hk,
      treeSSeq_two_mul_add_one_eq f hk, h1]
  · rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, treeSSeq_two_mul_eq f hk21,
      treeEnum_two_mul_add_one hk hk21, FHat_genT_mul, treeSSeq_two_mul_add_one_eq f hk,
      treeSSeq_two_mul_eq f hk, h2]
  · rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, treeSSeq_two_mul_add_one_eq f hk21,
      treeEnum_two_mul_add_one hk hk21, FHat_genT_mul, treeSSeq_two_mul_add_one_eq f hk, hs_k, h3]

private lemma treeSSeq_phiPoly_rec (β : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    treeSSeq (phiPoly β) (4 * k) = 2 * treeSSeq (phiPoly β) (2 * k) - treeSSeq (phiPoly β) k ∧
      treeSSeq (phiPoly β) (4 * k + 1) =
        2 * treeSSeq (phiPoly β) (2 * k) + treeSSeq (phiPoly β) (2 * k + 1) + (β : ℤ) ∧
      treeSSeq (phiPoly β) (4 * k + 2) =
        2 * treeSSeq (phiPoly β) (2 * k + 1) + treeSSeq (phiPoly β) (2 * k) + (β : ℤ) ∧
      treeSSeq (phiPoly β) (4 * k + 3) =
        2 * treeSSeq (phiPoly β) (2 * k + 1) - treeSSeq (phiPoly β) k :=
  treeSSeq_four_way_of_quadratic (c₀ := 1) (eval_phiPoly (β : ℤ))
    (phiPoly_nonvanishing_of_nonneg (Nat.cast_nonneg β)) hk
    (phiPoly_eval_pos_of_nonneg (Nat.cast_nonneg β) _)

/-- $4$-way $\mathcal{S}$-recursions and initial conditions for `phiPoly 0` (Abstract, Sections 5
and 6.1). -/
theorem treeSSeq_phiPoly_zero_recursions {k : ℕ} (hk : 1 ≤ k) :
    treeSSeq (phiPoly 0) 1 = 0 ∧ treeSSeq (phiPoly 0) 2 = 1 ∧ treeSSeq (phiPoly 0) 3 = 1 ∧
      treeSSeq (phiPoly 0) (4 * k) = 2 * treeSSeq (phiPoly 0) (2 * k) - treeSSeq (phiPoly 0) k ∧
      treeSSeq (phiPoly 0) (4 * k + 1) =
        2 * treeSSeq (phiPoly 0) (2 * k) + treeSSeq (phiPoly 0) (2 * k + 1) ∧
      treeSSeq (phiPoly 0) (4 * k + 2) =
        2 * treeSSeq (phiPoly 0) (2 * k + 1) + treeSSeq (phiPoly 0) (2 * k) ∧
      treeSSeq (phiPoly 0) (4 * k + 3) =
        2 * treeSSeq (phiPoly 0) (2 * k + 1) - treeSSeq (phiPoly 0) k := by
  obtain ⟨h0, h1, h2, h3⟩ := treeSSeq_phiPoly_rec 0 hk
  exact ⟨treeSSeq_one _, treeSSeq_two _, treeSSeq_three (by simp),
    h0, by simpa using h1, by simpa using h2, h3⟩

/-- Left-child vector recursion `L * sVec (phiPoly 0) k = sVec (phiPoly 0) (2 * k)` (`1 ≤ k`). -/
theorem netMatrixL_mulVec_sVec {k : ℕ} (hk : 1 ≤ k) :
    netMatrixL.mulVec (sVec (phiPoly 0) k) = sVec (phiPoly 0) (2 * k) := by
  obtain ⟨_, _, _, h0, h1, _, _⟩ := treeSSeq_phiPoly_zero_recursions hk
  conv_lhs => rw [sVec_def, netMatrixL_mulVec]
  conv_rhs => rw [sVec_def, show 2 * (2 * k) + 1 = 4 * k + 1 by ring,
    show 2 * (2 * k) = 4 * k by ring, h0, h1]

/-- Right-child vector recursion `R * sVec (phiPoly 0) k = sVec (phiPoly 0) (2 * k + 1)`. -/
theorem netMatrixR_mulVec_sVec {k : ℕ} (hk : 1 ≤ k) :
    netMatrixR.mulVec (sVec (phiPoly 0) k) = sVec (phiPoly 0) (2 * k + 1) := by
  obtain ⟨_, _, _, _, _, h2, h3⟩ := treeSSeq_phiPoly_zero_recursions hk
  conv_lhs => rw [sVec_def, netMatrixR_mulVec]
  conv_rhs => rw [sVec_def, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring,
    show 2 * (2 * k + 1) = 4 * k + 2 by ring, h2, h3]

/-- First $15$ terms of $\mathcal{S}_{\phi_0}(k)$ for $k = 1, \dots, 15$ (Abstract, Section 5). -/
theorem treeSSeqNat_phiPoly_zero_first_fifteen :
    (List.range 15).map (fun i ↦ treeSSeqNat (phiPoly 0) (i + 1)) =
      [0, 1, 1, 2, 3, 3, 2, 3, 7, 8, 5, 5, 8, 7, 3] := by
  have hr1 := treeSSeq_phiPoly_zero_recursions (k := 1) le_rfl
  have hr2 := treeSSeq_phiPoly_zero_recursions (k := 2) (by decide)
  have hr3 := treeSSeq_phiPoly_zero_recursions (k := 3) (by decide)
  norm_num [treeSSeq_def] at hr1 hr2 hr3
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, Nat.reduceAdd, List.cons.injEq, and_true]; zify; omega

/-- First three rows ($k = 1, \dots, 7$) of the $\Phi_0$ state-vector tree generated by
`netMatrixL` and `netMatrixR` from `![0, 1, 1]` (`main.tex:1729--1741`). -/
theorem sVec_phiPoly_zero_first_three_rows :
    sVec (phiPoly 0) 1 = ![0, 1, 1] ∧
      sVec (phiPoly 0) 2 = ![1, 2, 3] ∧ sVec (phiPoly 0) 3 = ![1, 3, 2] ∧
      sVec (phiPoly 0) 4 = ![2, 3, 7] ∧ sVec (phiPoly 0) 5 = ![3, 8, 5] ∧
      sVec (phiPoly 0) 6 = ![3, 5, 8] ∧ sVec (phiPoly 0) 7 = ![2, 7, 3] := by
  have h1 := sVec_phiPoly_zero_one
  have h2 : sVec (phiPoly 0) 2 = ![1, 2, 3] := by
    rw [← netMatrixL_mulVec_sVec le_rfl, h1, netMatrixL_mulVec]; norm_num
  have h3 : sVec (phiPoly 0) 3 = ![1, 3, 2] := by
    rw [← netMatrixR_mulVec_sVec le_rfl, h1, netMatrixR_mulVec]; norm_num
  have h4 : sVec (phiPoly 0) 4 = ![2, 3, 7] := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, ← netMatrixL_mulVec_sVec (by decide), h2, netMatrixL_mulVec]
    norm_num
  have h5 : sVec (phiPoly 0) 5 = ![3, 8, 5] := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, ← netMatrixR_mulVec_sVec (by decide), h2,
      netMatrixR_mulVec]
    norm_num
  have h6 : sVec (phiPoly 0) 6 = ![3, 5, 8] := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, ← netMatrixL_mulVec_sVec (by decide), h3, netMatrixL_mulVec]
    norm_num
  have h7 : sVec (phiPoly 0) 7 = ![2, 7, 3] := by
    rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, ← netMatrixR_mulVec_sVec (by decide), h3,
      netMatrixR_mulVec]
    norm_num
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Node-swap discrepancy in the 3-row $\Phi_0$ state-vector TikZ tree (`main.tex:1735, 1738`):
the right child of `![1, 2, 3]` is `R * ![1, 2, 3] = ![3, 8, 5] = sVec (phiPoly 0) 5` (not
`![3, 5, 8]`), while the left child of `![1, 3, 2]` is `L * ![1, 3, 2] = ![3, 5, 8] =
sVec (phiPoly 0) 6` (not `![3, 8, 5]`). -/
theorem sVec_phiPoly_zero_tree_swap_discrepancy :
    netMatrixR.mulVec ![1, 2, 3] = ![3, 8, 5] ∧
      netMatrixR.mulVec ![1, 2, 3] ≠ ![3, 5, 8] ∧
      netMatrixL.mulVec ![1, 3, 2] = ![3, 5, 8] ∧
      netMatrixL.mulVec ![1, 3, 2] ≠ ![3, 8, 5] ∧
      sVec (phiPoly 0) 5 = ![3, 8, 5] ∧ sVec (phiPoly 0) 6 = ![3, 5, 8] := by
  have hR : netMatrixR.mulVec ![1, 2, 3] = ![3, 8, 5] := by rw [netMatrixR_mulVec]; norm_num
  have hL : netMatrixL.mulVec ![1, 3, 2] = ![3, 5, 8] := by rw [netMatrixL_mulVec]; norm_num
  obtain ⟨_, _, _, _, h5, h6, _⟩ := sVec_phiPoly_zero_first_three_rows
  refine ⟨hR, fun h ↦ ?_, hL, fun h ↦ ?_, h5, h6⟩
  · have := congrFun (hR.symm.trans h) 1; norm_num at this
  · have := congrFun (hL.symm.trans h) 1; norm_num at this

/-- $4$-way $\mathcal{S}$-recursions and initial conditions for `phiPoly 1` (Section 6.2). -/
theorem treeSSeq_phiPoly_one_recursions {k : ℕ} (hk : 1 ≤ k) :
    treeSSeq (phiPoly 1) 1 = 0 ∧ treeSSeq (phiPoly 1) 2 = 1 ∧ treeSSeq (phiPoly 1) 3 = 1 ∧
      treeSSeq (phiPoly 1) (4 * k) = 2 * treeSSeq (phiPoly 1) (2 * k) - treeSSeq (phiPoly 1) k ∧
      treeSSeq (phiPoly 1) (4 * k + 1) =
        2 * treeSSeq (phiPoly 1) (2 * k) + treeSSeq (phiPoly 1) (2 * k + 1) + 1 ∧
      treeSSeq (phiPoly 1) (4 * k + 2) =
        2 * treeSSeq (phiPoly 1) (2 * k + 1) + treeSSeq (phiPoly 1) (2 * k) + 1 ∧
      treeSSeq (phiPoly 1) (4 * k + 3) =
        2 * treeSSeq (phiPoly 1) (2 * k + 1) - treeSSeq (phiPoly 1) k := by
  obtain ⟨h0, h1, h2, h3⟩ := treeSSeq_phiPoly_rec 1 hk
  exact ⟨treeSSeq_one _, treeSSeq_two _, treeSSeq_three (by simp),
    h0, by simpa using h1, by simpa using h2, h3⟩

/-- $4$-way $\mathcal{S}$-recursions and initial conditions for `phiPoly 3` (Section 6.4). -/
theorem treeSSeq_phiPoly_three_recursions {k : ℕ} (hk : 1 ≤ k) :
    treeSSeq (phiPoly 3) 1 = 0 ∧ treeSSeq (phiPoly 3) 2 = 1 ∧ treeSSeq (phiPoly 3) 3 = 1 ∧
      treeSSeq (phiPoly 3) (4 * k) = 2 * treeSSeq (phiPoly 3) (2 * k) - treeSSeq (phiPoly 3) k ∧
      treeSSeq (phiPoly 3) (4 * k + 1) =
        2 * treeSSeq (phiPoly 3) (2 * k) + treeSSeq (phiPoly 3) (2 * k + 1) + 3 ∧
      treeSSeq (phiPoly 3) (4 * k + 2) =
        2 * treeSSeq (phiPoly 3) (2 * k + 1) + treeSSeq (phiPoly 3) (2 * k) + 3 ∧
      treeSSeq (phiPoly 3) (4 * k + 3) =
        2 * treeSSeq (phiPoly 3) (2 * k + 1) - treeSSeq (phiPoly 3) k := by
  obtain ⟨h0, h1, h2, h3⟩ := treeSSeq_phiPoly_rec 3 hk
  exact ⟨treeSSeq_one _, treeSSeq_two _, treeSSeq_three (by simp),
    h0, by simpa using h1, by simpa using h2, h3⟩

/-- Initial $7$ values `0, 1, 1, 2, 3, 3, 2` of `treeSSeq (psiPoly 2)` (Section 6.3). -/
theorem treeSSeq_psiPoly_two_init :
    treeSSeq (psiPoly 2) 1 = 0 ∧ treeSSeq (psiPoly 2) 2 = 1 ∧ treeSSeq (psiPoly 2) 3 = 1 ∧
      treeSSeq (psiPoly 2) 4 = 2 ∧ treeSSeq (psiPoly 2) 5 = 3 ∧ treeSSeq (psiPoly 2) 6 = 3 ∧
      treeSSeq (psiPoly 2) 7 = 2 := by
  have hf_ne := psiPoly_nonvanishing_of_pos (β := 2) (by decide)
  have hf0 : ((psiPoly 2).eval 0).natAbs = 1 := by simp
  obtain ⟨h4, h7⟩ := treeSSeq_boundary hf_ne hf0 2
  have he2 : treeEnum ⟨2, by omega⟩ = genS := treeEnum_two
  have he3 : treeEnum ⟨3, by omega⟩ = genT ^ 1 := by rw [pow_one]; exact treeEnum_three
  exact ⟨treeSSeq_one _, treeSSeq_two _, treeSSeq_three hf0, by simpa using h4,
    by rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, treeSSeq_two_mul_add_one_eq _ (by omega), he2,
         FHat_genS, tBar_snd]; simp,
    by rw [show (6 : ℕ) = 2 * 3 by rfl, treeSSeq_two_mul_eq _ (by omega), he3,
         FHat_genT_pow hf_ne hf0 1, sBar_snd]; simp,
    by simpa using h7⟩

/-- $4$-way $\mathcal{S}$-recursions (`2 ≤ k`) and $7$ initial conditions for `psiPoly 2`
(Section 6.3). -/
theorem treeSSeq_psiPoly_two_recursions {k : ℕ} (hk : 2 ≤ k) :
    (treeSSeq (psiPoly 2) 1 = 0 ∧ treeSSeq (psiPoly 2) 2 = 1 ∧ treeSSeq (psiPoly 2) 3 = 1 ∧
      treeSSeq (psiPoly 2) 4 = 2 ∧ treeSSeq (psiPoly 2) 5 = 3 ∧ treeSSeq (psiPoly 2) 6 = 3 ∧
      treeSSeq (psiPoly 2) 7 = 2) ∧
      treeSSeq (psiPoly 2) (4 * k) = 2 * treeSSeq (psiPoly 2) (2 * k) - treeSSeq (psiPoly 2) k ∧
      treeSSeq (psiPoly 2) (4 * k + 1) =
        2 * treeSSeq (psiPoly 2) (2 * k) + treeSSeq (psiPoly 2) (2 * k + 1) + 2 ∧
      treeSSeq (psiPoly 2) (4 * k + 2) =
        2 * treeSSeq (psiPoly 2) (2 * k + 1) + treeSSeq (psiPoly 2) (2 * k) + 2 ∧
      treeSSeq (psiPoly 2) (4 * k + 3) =
        2 * treeSSeq (psiPoly 2) (2 * k + 1) - treeSSeq (psiPoly 2) k := by
  have hf_ne := psiPoly_nonvanishing_of_pos (β := 2) (by decide)
  have hk1 : 1 ≤ k := by omega
  have hA_ne : treeEnum ⟨k, hk1⟩ ≠ 1 := fun h1 ↦ by
    have : k = 1 := congrArg Subtype.val (treeEnum.injective (h1.trans treeEnum_mk_one.symm))
    omega
  obtain ⟨h0, h1, h2, h3⟩ := treeSSeq_four_way_of_quadratic (β := 2) (c₀ := -1)
    (fun x ↦ by rw [eval_psiPoly]; ring) hf_ne hk1
    (psiPoly_eval_pos_of_pos (by decide) (FHat_snd_pos_of_ne_one hf_ne hA_ne))
  exact ⟨treeSSeq_psiPoly_two_init, h0, by simpa using h1, by simpa using h2, h3⟩

/-- Sharpness of `k ≥ 2` in Section 6.3 Remark for `psiPoly 2` at `k = 1`. -/
theorem treeSSeq_psiPoly_two_one_discrepancy :
    (psiPoly 2).eval 0 = -1 ∧
      treeSSeq (psiPoly 2) 5 ≠ 2 * treeSSeq (psiPoly 2) 2 + treeSSeq (psiPoly 2) 3 + 2 ∧
      treeSSeq (psiPoly 2) 6 ≠ 2 * treeSSeq (psiPoly 2) 3 + treeSSeq (psiPoly 2) 2 + 2 := by
  obtain ⟨_, h2, h3, _, h5, h6, _⟩ := treeSSeq_psiPoly_two_init
  refine ⟨by simp, ?_, ?_⟩ <;> omega

private theorem isKRegular_of_four_way_recursion {s : ℕ → ℤ} {β : ℤ}
    (h0 : s 0 = 0) (h1 : s 1 = 0) (h3 : s 3 = 1) (h7 : s 7 = 2)
    (hrec : ∀ k : ℕ, 2 ≤ k →
      s (4 * k) = 2 * s (2 * k) - s k ∧ s (4 * k + 1) = 2 * s (2 * k) + s (2 * k + 1) + β ∧
        s (4 * k + 2) = 2 * s (2 * k + 1) + s (2 * k) + β ∧
        s (4 * k + 3) = 2 * s (2 * k + 1) - s k) :
    Computability.IsKRegular ℤ 2 s := by
  let M : Submodule ℤ (ℕ → ℤ) := Submodule.span ℤ (Computability.cutoffKernel 2 3 s)
  let u (f b : ℕ) : ℕ → ℤ := fun n ↦ s (2 ^ f * n + b)
  have hck : ∀ f ≤ 3, ∀ b < 2 ^ f, u f b ∈ M :=
    fun f hf b hb ↦ Submodule.subset_span (Computability.mem_cutoffKernel.mpr ⟨f, hf, b, hb, rfl⟩)
  let δ₀ : ℕ → ℤ := fun n ↦ if n = 0 then 1 else 0
  have hδ₀ : δ₀ ∈ M := by
    have heq : δ₀ = u 2 3 - (2 : ℤ) • u 1 1 + u 0 0 := funext fun n ↦ by
      simp only [δ₀, u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases n with _ | _ | m; · simp [h3, h1, h0]
      · norm_num [h7, h3, h1]
      · rw [ite_eq_right (by omega), show 2 ^ 2 * (m + 2) + 3 = 4 * (m + 2) + 3 by ring,
          show 2 ^ 1 * (m + 2) + 1 = 2 * (m + 2) + 1 by ring,
          show 2 ^ 0 * (m + 2) + 0 = m + 2 by ring, (hrec (m + 2) (by omega)).2.2.2]; ring
    rw [heq]; exact M.add_mem (M.sub_mem (hck 2 (by decide) 3 (by decide))
      (M.smul_mem 2 (hck 1 (by decide) 1 (by decide)))) (hck 0 (by decide) 0 (by decide))
  have hpos_eq : ∀ (g h : ℕ → ℤ), h ∈ M → (∀ n : ℕ, 1 ≤ n → g n = h n) → g ∈ M := fun g h hh hp ↦ by
    have heq : g = h + (g 0 - h 0) • δ₀ := funext fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [δ₀]
      · simp [δ₀, Nat.ne_of_gt hn, hp n hn]
    rw [heq]; exact M.add_mem hh (M.smul_mem _ hδ₀)
  let constβ : ℕ → ℤ := fun _ ↦ β
  have hconstβ : constβ ∈ M := hpos_eq constβ (u 3 5 - (2 : ℤ) • u 2 2 - u 2 3)
    (M.sub_mem (M.sub_mem (hck 3 le_rfl 5 (by decide))
      (M.smul_mem 2 (hck 2 (by decide) 2 (by decide)))) (hck 2 (by decide) 3 (by decide)))
    fun n hn ↦ by
      simp only [constβ, u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        show 2 ^ 3 * n + 5 = 4 * (2 * n + 1) + 1 by ring,
        show 2 ^ 2 * n + 2 = 2 * (2 * n + 1) by ring,
        show 2 ^ 2 * n + 3 = 2 * (2 * n + 1) + 1 by ring, (hrec (2 * n + 1) (by omega)).2.1]; ring
  have hlin (a b c : ℤ) {g₁ g₂ : ℕ → ℤ} (hg₁ : g₁ ∈ M) (hg₂ : g₂ ∈ M) :
      a • g₁ + b • g₂ + c • constβ ∈ M :=
    M.add_mem (M.add_mem (M.smul_mem a hg₁) (M.smul_mem b hg₂)) (M.smul_mem c hconstβ)
  refine Computability.isKRegular_of_oneStep_cutoff (E := 3) fun r hr ↦ ?_
  change u (3 + 1) r ∈ M
  set q := r / 4; set rem := r % 4; have hr_eq : 4 * q + rem = r := Nat.div_add_mod r 4
  have huk := hck 2 (by decide) q (by omega); have hu2k := hck 3 le_rfl (2 * q) (by omega)
  have hu2k1 := hck 3 le_rfl (2 * q + 1) (by omega)
  have hi1 : ∀ n : ℕ, 2 ^ 2 * n + q = 4 * n + q := fun _ ↦ by ring
  have hi2 : ∀ n : ℕ, 2 ^ 3 * n + 2 * q = 2 * (4 * n + q) := fun _ ↦ by ring
  have hi21 : ∀ n : ℕ, 2 ^ 3 * n + (2 * q + 1) = 2 * (4 * n + q) + 1 := fun _ ↦ by ring
  rcases (by have := Nat.mod_lt r (by decide : 0 < 4); omega :
      rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3) with hrem | hrem | hrem | hrem
  · refine hpos_eq _ _ (hlin 2 (-1) 0 hu2k huk) fun n hn ↦ by
      simp only [u, constβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi1, hi2,
        show 2 ^ (3 + 1) * n + r = 4 * (4 * n + q) by omega, (hrec (4 * n + q) (by omega)).1]; ring
  · refine hpos_eq _ _ (hlin 2 1 1 hu2k hu2k1) fun n hn ↦ by
      simp only [u, constβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi2, hi21,
        show 2 ^ (3 + 1) * n + r = 4 * (4 * n + q) + 1 by omega,
        (hrec (4 * n + q) (by omega)).2.1]; ring
  · refine hpos_eq _ _ (hlin 2 1 1 hu2k1 hu2k) fun n hn ↦ by
      simp only [u, constβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi2, hi21,
        show 2 ^ (3 + 1) * n + r = 4 * (4 * n + q) + 2 by omega,
        (hrec (4 * n + q) (by omega)).2.2.1]; ring
  · refine hpos_eq _ _ (hlin 2 (-1) 0 hu2k1 huk) fun n hn ↦ by
      simp only [u, constβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi1, hi21,
        show 2 ^ (3 + 1) * n + r = 4 * (4 * n + q) + 3 by omega,
        (hrec (4 * n + q) (by omega)).2.2.2]; ring

private theorem isKRegular_treeSSeq_phiPoly (β : ℕ) :
    Computability.IsKRegular ℤ 2 (treeSSeq (phiPoly β)) := by
  have hf_ne := phiPoly_nonvanishing_of_nonneg (β := (β : ℤ)) (Nat.cast_nonneg β)
  have hf0 : ((phiPoly (β : ℤ)).eval 0).natAbs = 1 := by simp
  exact isKRegular_of_four_way_recursion (treeSSeq_zero _) (treeSSeq_one _) (treeSSeq_three hf0)
    (by simpa using (treeSSeq_boundary hf_ne hf0 2).2)
    fun k hk ↦ treeSSeq_phiPoly_rec β (by omega)

/-- `treeSSeq (phiPoly 0)` is $2$-regular over `ℤ` (Abstract (4) and Section 5). -/
theorem isKRegular_treeSSeq_phiPoly_zero : Computability.IsKRegular ℤ 2 (treeSSeq (phiPoly 0)) :=
  isKRegular_treeSSeq_phiPoly 0

/-- `treeSSeq (phiPoly 1)` is $2$-regular over `ℤ` (Section 6). -/
theorem isKRegular_treeSSeq_phiPoly_one : Computability.IsKRegular ℤ 2 (treeSSeq (phiPoly 1)) :=
  isKRegular_treeSSeq_phiPoly 1

/-- `treeSSeq (psiPoly 2)` is $2$-regular over `ℤ` (Section 6). -/
theorem isKRegular_treeSSeq_psiPoly_two : Computability.IsKRegular ℤ 2 (treeSSeq (psiPoly 2)) := by
  obtain ⟨⟨h1, _, h3, _, _, _, h7⟩, _⟩ := treeSSeq_psiPoly_two_recursions (k := 2) le_rfl
  exact isKRegular_of_four_way_recursion (treeSSeq_zero _) h1 h3 h7
    fun k hk ↦ (treeSSeq_psiPoly_two_recursions hk).2

/-- `treeSSeq (phiPoly 3)` is $2$-regular over `ℤ` (Section 6). -/
theorem isKRegular_treeSSeq_phiPoly_three : Computability.IsKRegular ℤ 2 (treeSSeq (phiPoly 3)) :=
  isKRegular_treeSSeq_phiPoly 3

/-- Every enumerable polynomial `f : ℤ[X]` has a $2$-regular $\mathcal{S}$-sequence over `ℤ`. -/
theorem IsEnumerable.isKRegular_treeSSeq {f : ℤ[X]} (hf : IsEnumerable f) :
    Computability.IsKRegular ℤ 2 (treeSSeq f) := by
  have hneg : ∀ g : ℤ[X], treeSSeq (-g) = treeSSeq g := fun g ↦ funext (treeSSeq_neg g)
  rcases (isEnumerable_iff_mem_eight f).mp hf with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rw [hneg]) <;>
    first | exact isKRegular_treeSSeq_phiPoly_zero | exact isKRegular_treeSSeq_phiPoly_one |
      exact isKRegular_treeSSeq_psiPoly_two | exact isKRegular_treeSSeq_phiPoly_three

/-- Forward-shifted $2$-regularity of `n ↦ treeSSeq f (n + 1)` for enumerable `f`. -/
theorem IsEnumerable.isKRegular_treeSSeq_shift {f : ℤ[X]} (hf : IsEnumerable f) :
    Computability.IsKRegular ℤ 2 (fun n ↦ treeSSeq f (n + 1)) :=
  hf.isKRegular_treeSSeq.comp_add_one

/-- Explicit Allouche--Shallit finite-cutoff linear-combination representation (Section 5
Definition) for `treeSSeq f` of any enumerable polynomial `f`. -/
theorem IsEnumerable.exists_linearCombination_treeSSeq {f : ℤ[X]} (hf : IsEnumerable f) :
    ∃ E : ℕ, ∀ e > E, ∀ r < 2 ^ e, ∃ (m : ℕ) (c : Fin m → ℤ) (d b : Fin m → ℕ),
      (∀ i, d i ≤ E) ∧ (∀ i, b i < 2 ^ d i) ∧
        ∀ n, treeSSeq f (2 ^ e * n + r) = ∑ i, c i * treeSSeq f (2 ^ d i * n + b i) :=
  Computability.isKRegular_iff_exists_linearCombination.mp hf.isKRegular_treeSSeq

end RecursionsAndRegularity

section FibersPrimalityAndSummary

private noncomputable def fiberPosEquivDivisors {f : ℤ[X]} (hf : IsEnumerable f) (n : ℕ) :
    {k : {k : ℕ // 1 ≤ k} // treeSSeqPos f k = n} ≃ (f.eval (n : ℤ)).natAbs.divisors := by
  have hf_ne := hf.eval_ne_zero
  let eTree : {k : ℕ // 1 ≤ k} ≃ divisorPairs f :=
    treeEnum.trans (Equiv.ofBijective _ ((isEnumerable_iff_bijective_FHatDiv hf_ne).mp hf))
  have hdiv : ∀ m : ℕ, (m, n) ∈ divisorPairs f ↔ m ∈ (f.eval (n : ℤ)).natAbs.divisors := fun m ↦ by
    rw [mem_divisorPairs_iff, Int.natCast_dvd, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h, Int.natAbs_ne_zero.mpr (hf_ne n)⟩, fun h ↦ h.1⟩
  refine (Equiv.subtypeEquiv (q := fun p : divisorPairs f ↦ (p : ℕ × ℕ).2 = n) eTree
    fun k ↦ by simp [eTree, treeSSeqPos]).trans
    { toFun := fun ⟨⟨⟨m, _⟩, hp⟩, hn'⟩ ↦ ⟨m, by dsimp at hn'; subst hn'; exact (hdiv m).mp hp⟩
      invFun := fun ⟨m, hm⟩ ↦ ⟨⟨(m, n), (hdiv m).mpr hm⟩, rfl⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hn'⟩ ↦ by dsimp at hn'; subst hn'; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- **Fiber Cardinality Identity** (Abstract (2) and Section 6):
`Nat.card {k // treeSSeqPos f k = n} = σ 0 |f(n)|` for every enumerable `f` and `n : ℕ`. -/
theorem IsEnumerable.card_treeSSeqPos_fiber {f : ℤ[X]} (hf : IsEnumerable f) (n : ℕ) :
    Nat.card {k : {k : ℕ // 1 ≤ k} // treeSSeqPos f k = n} =
      ArithmeticFunction.sigma 0 (f.eval (n : ℤ)).natAbs := by
  rw [Nat.card_congr (fiberPosEquivDivisors hf n), Nat.card_eq_fintype_card, Fintype.card_coe,
    ArithmeticFunction.sigma_zero_apply]

/-- Fiber cardinality specialized to `phiPoly 0` (Abstract (2) and Section 5). -/
theorem card_treeSSeqPos_phiPoly_zero_fiber (n : ℕ) :
    Nat.card {k : {k : ℕ // 1 ≤ k} // treeSSeqPos (phiPoly 0) k = n} =
      ArithmeticFunction.sigma 0 (n ^ 2 + 1) := by
  have habs : ((phiPoly 0).eval (n : ℤ)).natAbs = n ^ 2 + 1 := by
    rw [show (phiPoly 0).eval (n : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) by simp, Int.natAbs_natCast]
  rw [isEnumerable_phiPoly_zero.card_treeSSeqPos_fiber n, habs]

private lemma fiber_eq_boundary_iff_forall_interior_snd_ne {f : ℤ[X]}
    (hf : ∀ m : ℕ, f.eval (m : ℤ) ≠ 0) (hf0 : (f.eval 0).natAbs = 1) (n : ℕ) :
    {k : ℕ | 1 ≤ k ∧ treeSSeqNat f k = n} = {2 ^ n, 2 ^ (n + 1) - 1} ↔
      ∀ A : SpecialLinearNat, IsInterior A → (FHat f A).2 ≠ n := by
  have hpos_r : 1 ≤ 2 ^ (n + 1) - 1 := by have := @Nat.one_le_two_pow n; rw [pow_succ']; omega
  constructor
  · intro hset A hint hFA
    set k := treeEnum.symm A
    have hAk : treeEnum k = A := treeEnum.apply_symm_apply A
    have hk_mem : k.1 ∈ {k : ℕ | 1 ≤ k ∧ treeSSeqNat f k = n} := ⟨k.2,
      by rw [treeSSeqNat_of_pos f k.2, show (⟨k.1, k.2⟩ : {j : ℕ // 1 ≤ j}) = k from rfl, hAk, hFA]⟩
    rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hk_mem
    rcases hk_mem with hkL | hkR
    · exact ((isInterior_iff_ne_pow A).mp hint).1 n
        (by rw [← hAk, show k = ⟨2 ^ n, Nat.one_le_two_pow⟩ from Subtype.ext hkL, treeEnum_two_pow])
    · exact ((isInterior_iff_ne_pow A).mp hint).2 n
        (by rw [← hAk, show k = ⟨2 ^ (n + 1) - 1, hpos_r⟩ from Subtype.ext hkR,
          treeEnum_two_pow_succ_sub_one n hpos_r])
  · intro hno; ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hk1, hSk⟩ ↦ ?_, ?_⟩
    · have hFA : (FHat f (treeEnum ⟨k, hk1⟩)).2 = n := by rwa [← treeSSeqNat_of_pos f hk1]
      have hnot_int : ¬ IsInterior (treeEnum ⟨k, hk1⟩) := fun hint ↦ hno _ hint hFA
      rw [isInterior_iff_ne_pow, not_and_or] at hnot_int; push Not at hnot_int
      rcases hnot_int with ⟨j, hj⟩ | ⟨j, hj⟩
      · obtain rfl : j = n := by rwa [hj, FHat_genS_pow] at hFA
        left; exact congrArg Subtype.val (treeEnum.injective (hj.trans (treeEnum_two_pow j).symm))
      · obtain rfl : j = n := by rwa [hj, FHat_genT_pow hf hf0] at hFA
        right; exact congrArg Subtype.val
          (treeEnum.injective (hj.trans (treeEnum_two_pow_succ_sub_one j hpos_r).symm))
    · rintro (rfl | rfl); · exact ⟨Nat.one_le_two_pow, treeSSeqNat_two_pow f n⟩
      · exact ⟨hpos_r, treeSSeqNat_two_pow_succ_sub_one hf hf0 n⟩

/-- **Primality Criterion via $\mathcal{S}$-Fibers** (Abstract (3) and Section 6): for every
enumerable `f` and `1 ≤ n`, `|f(n)|` is prime iff `S⁻¹({n}) = {2 ^ n, 2 ^ (n + 1) - 1}`. -/
theorem IsEnumerable.natAbs_eval_prime_iff_fiber_eq {f : ℤ[X]} (hf : IsEnumerable f)
    {n : ℕ} (hn : 1 ≤ n) :
    (f.eval (n : ℤ)).natAbs.Prime ↔
      {k : ℕ | 1 ≤ k ∧ treeSSeqNat f k = n} = {2 ^ n, 2 ^ (n + 1) - 1} := by
  have hf_ne := hf.eval_ne_zero; have hf0 := hf.natAbs_eval_zero
  have hbij := (isEnumerable_iff_bijective_FHatDiv hf_ne).mp hf
  have hgt : n < (f.eval (n : ℤ)).natAbs := lt_natAbs_eval_of_pos hf hn
  constructor
  · intro hprime; rw [fiber_eq_boundary_iff_forall_interior_snd_ne hf_ne hf0 n]
    intro A hint hFA
    have hdvd : (FHat f A).1 ∣ (f.eval (n : ℤ)).natAbs := by
      rw [← hFA]; exact Int.natCast_dvd.mp (mem_divisorPairs_iff.mp (FHat_mem_divisorPairs hf_ne A))
    rcases hprime.eq_one_or_self_of_dvd _ hdvd with hm1 | hmN
    · exact ((isInterior_iff_ne_pow A).mp hint).1 n
        (hbij.1 (Subtype.ext (Prod.ext (by simp [hm1]) (by simp [hFA]))))
    · exact ((isInterior_iff_ne_pow A).mp hint).2 n (hbij.1 (Subtype.ext (Prod.ext
        (by simp [hmN, FHat_genT_pow hf_ne hf0]) (by simp [hFA, FHat_genT_pow hf_ne hf0]))))
  · intro hset; rw [Nat.prime_def]; refine ⟨by omega, fun m hm_dvd ↦ ?_⟩
    obtain ⟨A, hA⟩ := hbij.2 ⟨(m, n), mem_divisorPairs_iff.mpr (Int.natCast_dvd.mpr hm_dvd)⟩
    have hFA : FHat f A = (m, n) := by simpa using congrArg Subtype.val hA
    have hnot_int : ¬ IsInterior A := fun hint ↦
      (fiber_eq_boundary_iff_forall_interior_snd_ne hf_ne hf0 n).mp hset A hint (by simp [hFA])
    rw [isInterior_iff_ne_pow, not_and_or] at hnot_int; push Not at hnot_int
    rcases hnot_int with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [FHat_genS_pow] at hFA; exact Or.inl (congrArg Prod.fst hFA).symm
    · rw [FHat_genT_pow hf_ne hf0] at hFA
      obtain rfl : j = n := congrArg Prod.snd hFA
      exact Or.inr (congrArg Prod.fst hFA).symm

/-- **Interior-Tree Primality Criterion** (Section 5): for enumerable `f` and `1 ≤ n`, `|f(n)|` is
prime iff `n` is absent from the interior of the divisor-pair tree. -/
theorem IsEnumerable.natAbs_eval_prime_iff_forall_interior_snd_ne {f : ℤ[X]} (hf : IsEnumerable f)
    {n : ℕ} (hn : 1 ≤ n) :
    (f.eval (n : ℤ)).natAbs.Prime ↔ ∀ A : SpecialLinearNat, IsInterior A → (FHat f A).2 ≠ n :=
  (hf.natAbs_eval_prime_iff_fiber_eq hn).trans
    (fiber_eq_boundary_iff_forall_interior_snd_ne hf.eval_ne_zero hf.natAbs_eval_zero n)

/-- Primality criterion specialized to `phiPoly 0` (`n ^ 2 + 1`, Abstract (3)). -/
theorem prime_sq_add_one_iff_treeSSeq_fiber {n : ℕ} (hn : 1 ≤ n) :
    (n ^ 2 + 1).Prime ↔
      {k : ℕ | 1 ≤ k ∧ treeSSeqNat (phiPoly 0) k = n} = {2 ^ n, 2 ^ (n + 1) - 1} := by
  have habs : ((phiPoly 0).eval (n : ℤ)).natAbs = n ^ 2 + 1 := by
    rw [show (phiPoly 0).eval (n : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) by simp, Int.natAbs_natCast]
  rw [← habs]; exact isEnumerable_phiPoly_zero.natAbs_eval_prime_iff_fiber_eq hn

/-- Explicit `n = 0` discrepancy for Abstract (3) and Sections 5--6: `S⁻¹({0}) = {1} =
{2 ^ 0, 2 ^ (0 + 1) - 1}` and `0` is absent from the interior, yet `|f(0)| = 1` is not prime. -/
theorem treeSSeq_zero_fiber_discrepancy {f : ℤ[X]} (hf : IsEnumerable f) :
    {k : ℕ | 1 ≤ k ∧ treeSSeqNat f k = 0} = {2 ^ 0, 2 ^ (0 + 1) - 1} ∧
      (∀ A : SpecialLinearNat, IsInterior A → (FHat f A).2 ≠ 0) ∧
      ¬ (f.eval 0).natAbs.Prime := by
  have hno : ∀ A : SpecialLinearNat, IsInterior A → (FHat f A).2 ≠ 0 := fun A hint ↦ by
    have hA_ne : A ≠ 1 := fun h1 ↦ ((isInterior_iff_ne_pow A).mp hint).1 0 (by simp [h1])
    have := FHat_snd_pos_of_ne_one hf.eval_ne_zero hA_ne; omega
  exact ⟨(fiber_eq_boundary_iff_forall_interior_snd_ne hf.eval_ne_zero hf.natAbs_eval_zero 0).mpr
    hno, hno, by rw [hf.natAbs_eval_zero]; exact Nat.not_prime_one⟩

/-- **Section 6 Complete Summary Theorem** for every enumerable polynomial `f : ℤ[X]` (in
particular each `f ∈ {phiPoly 0, phiPoly 1, psiPoly 2, phiPoly 3}`). -/
theorem enumerable_treeSSeq_summary {f : ℤ[X]} (hf : IsEnumerable f) :
    Computability.IsKRegular ℤ 2 (treeSSeq f) ∧
      (∀ n : ℕ, 1 ≤ n → ((f.eval (n : ℤ)).natAbs.Prime ↔
        {k : ℕ | 1 ≤ k ∧ treeSSeqNat f k = n} = {2 ^ n, 2 ^ (n + 1) - 1})) ∧
      (∀ n : ℕ, Nat.card {k : {k : ℕ // 1 ≤ k} // treeSSeqPos f k = n} =
        ArithmeticFunction.sigma 0 (f.eval (n : ℤ)).natAbs) ∧
      (∀ k : {k : ℕ // 1 ≤ k}, FHat f (treeEnum k) =
        (treeSSeqNat f (2 * k.1) - treeSSeqNat f k.1, treeSSeqNat f k.1)) :=
  ⟨hf.isKRegular_treeSSeq, fun _ hn ↦ hf.natAbs_eval_prime_iff_fiber_eq hn,
    hf.card_treeSSeqPos_fiber, FHat_treeEnum_eq_treeSSeqNat f⟩

end FibersPrimalityAndSummary

end Papers.arxiv_2405_03552
