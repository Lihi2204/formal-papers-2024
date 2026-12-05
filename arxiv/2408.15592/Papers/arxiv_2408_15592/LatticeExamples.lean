module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MinimalCode
public import Papers.arxiv_2408_15592.LatticeMinimal
public import Papers.arxiv_2408_15592.QBinomialBounds
public import Papers.arxiv_2408_15592.RankSupport

import TauCeti.Order.Chain

/-!
# Metric Specializations and Cartesian Products of Lattice-Supported Codes

This module formalizes the first four lattice-support instantiations in Section 3.1 of Yang Xu,
Haibin Kan, and Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric* under standard Lean
axioms:

1. **Rank-metric codes (`hasLatticeLength_submodule_fin_fun`,
   `isSublinearSupport_rowSupport`)**: the subspace lattice of $\mathbb{F}^n$ has length $n$
   with length function $\dim_{\mathbb{F}}$, word rank support satisfies the lattice-support
   axioms with $\mu(U) = \langle U \rangle_{\mathbb{E}}$ of $\mathbb{E}$-dimension
   $\dim_{\mathbb{F}} U$ and $\lambda(A) = \chi(A)$, recovering rank-minimal subcodes,
   $r$-minimal rank-metric codes, and generalized rank weights.
2. **Hamming-metric codes (`hasLatticeLength_finset_fin`, `hammingWordSupport`)**: the subset
   lattice `Finset (Fin n)` has length $n$ with length function `Finset.card`, coordinate support
   recovers `Submodule.coordSupport` and `TauCeti.LinearCode.IsMinimalCode`, and for any generator
   matrix $G \in M_{k \times n}(R)$ of $C$, Hamming minimality of $B G$ is equivalent to
   $\langle B^\bot \cap \mathrm{col}(G) \rangle_R = B^\bot$ while $r$-minimality of $C$ is
   equivalent to $\mathrm{col}(G)$ being a cutting $r$-blocking set.
3. **General finite Cartesian products (`hasLatticeLength_pi`, `piSupport`)**: finite products of
   lattice-supported modules inherit lattice length $\sum_i w_i$, additive rank
   $\sum_i \mathrm{rk}(g_i)$, product support submodules, and coordinatewise set supports;
   furthermore, $\sigma$-minimal subcodes of $M = \prod_i C_i$ are precisely products
   $\prod_i D_i$ of $\xi_i$-minimal subcodes, and for $1 \le r \le \dim_R M - 1$, $M$ is
   $(\sigma, r)$-minimal if and only if all factors except one vanish and the remaining factor is
   $(\xi_l, r)$-minimal.
4. **Sum-rank metric codes (`sumRankWordSupport`, `IsSumRankMinimalIn`,
   `IsSumRankMinimalCode`)**: instantiating the product construction with coordinatewise rank
   supports over $\prod_{i=1}^t \mathbb{E}^{w_i}$.

## Source correspondence

* `main.tex`, Section 3.1 (lines 364–403):
  * Example 3.1 (lines 368–370): rank-metric instantiation.
  * Example 3.2 (lines 377–381): Hamming-metric instantiation and generator-matrix criteria.
  * Example 3.3 (lines 387–391): sum-rank-metric instantiation.
  * Example 3.4 (lines 397–401): Cartesian product instantiation and product characterizations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15592

namespace LatticeSupport

/-! ### Rank-metric support on the subspace lattice of $\mathbb{F}^n$ -/

section RankMetricExample

private lemma injOn_finrank_of_isChain {F : Type*} [DivisionRing F] {n : ℕ}
    {I : Set (Submodule F (Fin n → F))} (hI : IsChain (· ≤ ·) I) :
    Set.InjOn (fun U : Submodule F (Fin n → F) ↦ Module.finrank F U) I := by
  intro A hA B hB hdim
  rcases hI.total hA hB with hAB | hBA
  · exact Submodule.eq_of_le_of_finrank_eq hAB hdim
  · exact (Submodule.eq_of_le_of_finrank_eq hBA hdim.symm).symm

/-- The subspace lattice `Submodule F (Fin n → F)` over a division ring `F` has lattice length
`n`. -/
theorem hasLatticeLength_submodule_fin_fun (F : Type*) [DivisionRing F] (n : ℕ) :
    HasLatticeLength (Submodule F (Fin n → F)) n := by
  refine ⟨fun I hI ↦ ?_, ?_⟩
  · have hmaps : Set.MapsTo (fun U : Submodule F (Fin n → F) ↦ Module.finrank F U) I
        (Finset.range (n + 1) : Set ℕ) := fun U _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le ((Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun F))
    have hinj := injOn_finrank_of_isChain hI
    have hfin : I.Finite :=
      ((Finset.finite_toSet (Finset.range (n + 1))).subset hmaps.image_subset).of_finite_image hinj
    refine ⟨hfin, ?_⟩
    calc I.ncard
        ≤ (Finset.range (n + 1) : Set ℕ).ncard :=
          Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
      _ = n + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  · let flag : ℕ → Submodule F (Fin n → F) := fun k ↦
      Submodule.span F ((fun j : Fin n ↦ Pi.single j (1 : F)) '' {j : Fin n | j.1 < k})
    have hmono : Monotone flag := fun a b hab ↦
      Submodule.span_mono (Set.image_mono fun j hj ↦ Nat.lt_of_lt_of_le hj hab)
    have hchain : IsChain (· ≤ ·) (flag '' (Finset.range (n + 1) : Set ℕ)) := by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ -
      exact (le_total a b).imp (fun h ↦ hmono h) (fun h ↦ hmono h)
    have hinj : Set.InjOn flag (Finset.range (n + 1) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      by_contra hne
      have hzero : ∀ {u v : ℕ}, u < v → v ≤ n → flag u ≠ flag v := by
        intro u v huv hvn heq
        let j₀ : Fin n := ⟨u, by omega⟩
        have hmem_v : Pi.single j₀ (1 : F) ∈ flag v :=
          Submodule.subset_span ⟨j₀, huv, rfl⟩
        have hmem_u : Pi.single j₀ (1 : F) ∈ flag u := heq ▸ hmem_v
        have hval0 : ∀ w ∈ flag u, w j₀ = 0 := fun w hw ↦ by
          induction hw using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨j, hj, rfl⟩
            have hjne : j ≠ j₀ := fun h ↦ by subst h; exact Nat.lt_irrefl u hj
            exact Pi.single_eq_of_ne (M := fun _ ↦ F) hjne.symm 1
          | zero => rfl
          | add x y _ _ hx hy => simp [hx, hy]
          | smul c x _ hx => simp [hx]
        have h10 := hval0 _ hmem_u
        rw [Pi.single_eq_same] at h10
        exact one_ne_zero h10
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hzero hlt (by omega) hab
      · exact hzero hgt (by omega) hab.symm
    exact ⟨flag '' (Finset.range (n + 1) : Set ℕ), hchain,
      (Finset.finite_toSet _).image flag,
      by rw [hinj.ncard_image, Set.ncard_coe_finset, Finset.card_range]⟩

/-- On `Submodule F (Fin n → F)`, the lattice length function `latticeRk` agrees with
`Module.finrank F`. -/
@[simp, grind =]
theorem latticeRk_submodule_fin_fun {F : Type*} [DivisionRing F] {n : ℕ}
    (U : Submodule F (Fin n → F)) :
    latticeRk U = Module.finrank F U := by
  have hY := hasLatticeLength_submodule_fin_fun F n
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hImax, _, hIcard⟩ := exists_chain_ncard_eq_latticeRk_add_one hY U
    have hmaps : Set.MapsTo (fun W : Submodule F (Fin n → F) ↦ Module.finrank F W) I
        (Finset.range (Module.finrank F U + 1) : Set ℕ) := fun W hW ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Submodule.finrank_mono (hImax.2 hW))
    have hle := Set.ncard_le_ncard_of_injOn _ hmaps (injOn_finrank_of_isChain hI)
      (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at hle
    omega
  · suffices ∀ k : ℕ, ∀ W : Submodule F (Fin n → F), Module.finrank F W = k → k ≤ latticeRk W from
      this (Module.finrank F U) U rfl
    intro k
    induction k with
    | zero => intros; exact Nat.zero_le _
    | succ k ih =>
      intro W hW
      obtain ⟨V, hVW, hVk⟩ :=
        Submodule.exists_le_and_finrank_eq W (by omega : k ≤ Module.finrank F W)
      have hVlt : V < W := lt_of_le_of_ne hVW fun heq ↦ by rw [heq] at hVk; omega
      have hlt := latticeRk_lt_of_lt hY hVlt
      have hk := ih V hVk
      omega

/-- Word rank support `_root_.RankMetric.rowSupport F E` is an `E`-sublinear support map into
`Submodule F (Fin n → F)`. -/
theorem isSublinearSupport_rowSupport (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n : ℕ) :
    IsSublinearSupport E (_root_.RankMetric.rowSupport F E (ι := Fin n)) :=
  ⟨RankMetric.rowSupport_zero, RankMetric.rowSupport_add_le, RankMetric.rowSupport_smul_le⟩

/-- For a finite-dimensional field extension `E / F`, the support submodule `μ(U)` of
`_root_.RankMetric.rowSupport F E` at `U : Submodule F (Fin n → F)` equals the `E`-linear span of
the embedded vectors of `U`. -/
theorem supportSubmodule_rowSupport_eq_span {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {n : ℕ} (U : Submodule F (Fin n → F)) :
    supportSubmodule E (_root_.RankMetric.rowSupport F E)
        (isSublinearSupport_rowSupport F E n) U =
      Submodule.span E (RankMetric.embedWord F E n '' (U : Set (Fin n → F))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro α hα
    rw [mem_supportSubmodule_iff] at hα
    let τ := Module.finBasis F E
    have hgen : (_root_.RankMetric.basisCoordMatrix τ α).generatedBy ≤ U := by
      rwa [← RankMetric.rowSupport_eq_generatedBy_basisCoordMatrix τ α]
    have hsum : α = ∑ r : Fin (Module.finrank F E),
        τ r • RankMetric.embedWord F E n ((_root_.RankMetric.basisCoordMatrix τ α).row r) := by
      ext j
      rw [← RankMetric.basis_sum_basisCoordMatrix τ α j]
      simp only [Finset.sum_apply, Pi.smul_apply, RankMetric.embedWord_apply, Matrix.row_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.smul_def, smul_eq_mul, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, hgen (Matrix.row_mem_generatedBy _ r), rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, mem_supportSubmodule_iff]
    rintro v hv
    obtain ⟨f, hf⟩ := (_root_.RankMetric.mem_rowSupport_iff F E _ v).mp hv
    have heq : v = f 1 • u := by
      ext j
      rw [← hf j, RankMetric.embedWord_apply, Algebra.algebraMap_eq_smul_one, map_smul,
        Pi.smul_apply, smul_eq_mul, mul_comm, smul_eq_mul]
    rw [heq]
    exact U.smul_mem (f 1) hu

/-- For a finite-dimensional field extension `E / F`, the `E`-dimension of the rank-support
submodule `μ(U)` equals `latticeRk U` (`= Module.finrank F U`). -/
theorem finrank_supportSubmodule_rowSupport {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {n : ℕ} (U : Submodule F (Fin n → F)) :
    Module.finrank E (supportSubmodule E (_root_.RankMetric.rowSupport F E)
        (isSublinearSupport_rowSupport F E n) U) = latticeRk U := by
  rw [supportSubmodule_rowSupport_eq_span, latticeRk_submodule_fin_fun]
  let b := Module.finBasis F U
  let v : Fin (Module.finrank F U) → (Fin n → E) := fun i ↦ RankMetric.embedWord F E n (b i)
  have hspan : Submodule.span E (RankMetric.embedWord F E n '' (U : Set (Fin n → F))) =
      Submodule.span E (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨u, hu, rfl⟩
      have hrepr : u = ∑ i, b.repr ⟨u, hu⟩ i • (b i : Fin n → F) := by
        have h := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩).symm
        simp only [Submodule.coe_sum, SetLike.val_smul] at h
        exact h
      have hemb : RankMetric.embedWord F E n u =
          ∑ i, algebraMap F E (b.repr ⟨u, hu⟩ i) • v i := by
        conv_lhs => rw [hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, algebraMap_smul]
      rw [hemb]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(b i : Fin n → F), (b i).2, rfl⟩
  have hli : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    let τ := Module.finBasis F E
    apply τ.repr.injective
    ext r
    simp only [map_zero, Finsupp.zero_apply]
    let f : E →ₗ[F] F := τ.coord r
    have hsumU : ∑ i : Fin (Module.finrank F U), f (c i) • b i = 0 := by
      apply Subtype.ext
      ext j
      have hj := congrArg f (congrFun hc j)
      simp only [Pi.zero_apply, map_zero, Finset.sum_apply, Pi.smul_apply, v,
        RankMetric.embedWord_apply, smul_eq_mul, map_sum] at hj
      have hj' : ∑ i : Fin (Module.finrank F U), f (c i) * (b i : Fin n → F) j = 0 := by
        rw [← hj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsm : c i * algebraMap F E ((b i : Fin n → F) j) =
            (b i : Fin n → F) j • c i := by
          rw [Algebra.smul_def, mul_comm]
        rw [hsm, map_smul, smul_eq_mul, mul_comm]
      simpa [Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using hj'
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ f (c i)) hsumU i₀
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Set support `setSupport` with respect to `_root_.RankMetric.rowSupport F E` agrees with
`RankMetric.rankSupport F`. -/
theorem setSupport_rowSupport_eq_rankSupport {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (A : Set (Fin n → E)) :
    setSupport (hasLatticeLength_submodule_fin_fun F n) (_root_.RankMetric.rowSupport F E) A =
      RankMetric.rankSupport F A := by
  rw [setSupport_def, latticeSup_eq_sSup, sSup_image, RankMetric.rankSupport_def]

/-- `IsSigmaMinimalSubcode` with respect to `_root_.RankMetric.rowSupport F E` is equivalent to
`RankMetric.IsRankMinimalIn F D C`. -/
theorem isSigmaMinimalSubcode_rowSupport_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (C D : Submodule E (Fin n → E)) :
    IsSigmaMinimalSubcode (hasLatticeLength_submodule_fin_fun F n)
        (_root_.RankMetric.rowSupport F E) C D ↔
      RankMetric.IsRankMinimalIn F D C := by
  simp only [isSigmaMinimalSubcode_iff, RankMetric.isRankMinimalIn_iff,
    setSupport_rowSupport_eq_rankSupport]

/-- `IsSigmaMinimalCode` with respect to `_root_.RankMetric.rowSupport F E` is equivalent to
`RankMetric.IsRankMinimalCode F C r`. -/
theorem isSigmaMinimalCode_rowSupport_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (C : Submodule E (Fin n → E)) (r : ℕ) :
    IsSigmaMinimalCode (hasLatticeLength_submodule_fin_fun F n)
        (_root_.RankMetric.rowSupport F E) C r ↔
      RankMetric.IsRankMinimalCode F C r := by
  rw [isSigmaMinimalCode_iff, RankMetric.isRankMinimalCode_def]
  simp only [isSigmaMinimalSubcode_rowSupport_iff]

/-- Generalized lattice weight with respect to `_root_.RankMetric.rowSupport F E` agrees with
`RankMetric.genRankWeight F`. -/
theorem genLatticeWeight_rowSupport_eq_genRankWeight {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (C : Submodule E (Fin n → E)) (r : ℕ) :
    genLatticeWeight (hasLatticeLength_submodule_fin_fun F n)
        (_root_.RankMetric.rowSupport F E) C r =
      RankMetric.genRankWeight F C r := by
  rw [genLatticeWeight_def, RankMetric.genRankWeight_def]
  congr 1
  ext w
  simp [setSupport_rowSupport_eq_rankSupport, RankMetric.rankWeight_def, and_assoc]

end RankMetricExample

/-! ### Hamming-metric support on `Finset (Fin n)` -/

section HammingExample

private lemma injOn_card_of_isChain {n : ℕ} {I : Set (Finset (Fin n))} (hI : IsChain (· ≤ ·) I) :
    Set.InjOn Finset.card I := by
  intro a ha b hb hcard
  rcases hI.total ha hb with hab | hba
  · exact Finset.eq_of_subset_of_card_le hab hcard.ge
  · exact (Finset.eq_of_subset_of_card_le hba hcard.le).symm

/-- The subset lattice `Finset (Fin n)` has lattice length `n`. -/
theorem hasLatticeLength_finset_fin (n : ℕ) : HasLatticeLength (Finset (Fin n)) n := by
  refine ⟨fun I hI ↦ ⟨Set.toFinite I, ?_⟩, ?_⟩
  · have hmaps : Set.MapsTo Finset.card I (Finset.range (n + 1) : Set ℕ) := fun s _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le ((Finset.card_le_univ s).trans_eq (Fintype.card_fin n))
    calc I.ncard
        ≤ (Finset.range (n + 1) : Set ℕ).ncard :=
          Set.ncard_le_ncard_of_injOn _ hmaps (injOn_card_of_isChain hI) (Finset.finite_toSet _)
      _ = n + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  · let flag : ℕ → Finset (Fin n) := fun k ↦ Finset.univ.filter fun j : Fin n ↦ j.1 < k
    have hmono : Monotone flag := fun a b hab _ hj ↦ by
      simp only [flag, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Nat.lt_of_lt_of_le hj hab
    have hchain : IsChain (· ≤ ·) (flag '' (Finset.range (n + 1) : Set ℕ)) := by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ -
      exact (le_total a b).imp (fun h ↦ hmono h) (fun h ↦ hmono h)
    have hinj : Set.InjOn flag (Finset.range (n + 1) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      by_contra hne
      have hdistinct : ∀ {u v : ℕ}, u < v → v ≤ n → flag u ≠ flag v := by
        intro u v huv hvn heq
        let j₀ : Fin n := ⟨u, by omega⟩
        have hmem : j₀ ∈ flag v := by simp [flag, j₀, huv]
        have hnot : j₀ ∉ flag u := by simp [flag, j₀]
        exact hnot (heq ▸ hmem)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdistinct hlt (by omega) hab
      · exact hdistinct hgt (by omega) hab.symm
    exact ⟨flag '' (Finset.range (n + 1) : Set ℕ), hchain,
      (Finset.finite_toSet _).image flag,
      by rw [hinj.ncard_image, Set.ncard_coe_finset, Finset.card_range]⟩

/-- On `Finset (Fin n)`, the lattice length function `latticeRk` agrees with `Finset.card`. -/
@[simp, grind =]
theorem latticeRk_finset_fin {n : ℕ} (I : Finset (Fin n)) : latticeRk I = I.card := by
  have hY := hasLatticeLength_finset_fin n
  refine le_antisymm ?_ ?_
  · obtain ⟨J, hJ, hJmax, _, hJcard⟩ := exists_chain_ncard_eq_latticeRk_add_one hY I
    have hmaps : Set.MapsTo Finset.card J (Finset.range (I.card + 1) : Set ℕ) := fun s hs ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.card_le_card (hJmax.2 hs))
    have hle := Set.ncard_le_ncard_of_injOn _ hmaps (injOn_card_of_isChain hJ)
      (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at hle
    omega
  · induction I using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha]
      have hlt := latticeRk_lt_of_lt hY (Finset.ssubset_insert ha)
      omega

/-- Hamming coordinate support `{i : Fin n | α i ≠ 0}` of a word `α : Fin n → R`. -/
noncomputable def hammingWordSupport {R : Type*} [Zero R] {n : ℕ}
    (α : Fin n → R) : Finset (Fin n) :=
  let _ : DecidablePred (fun i : Fin n ↦ α i ≠ 0) := Classical.decPred _
  Finset.univ.filter fun i ↦ α i ≠ 0

/-- Definitional expansion of `hammingWordSupport`. -/
theorem hammingWordSupport_def {R : Type*} [Zero R] {n : ℕ} [DecidableEq R] (α : Fin n → R) :
    hammingWordSupport α = Finset.univ.filter fun i ↦ α i ≠ 0 := by
  ext i
  simp [hammingWordSupport]

/-- Coordinate membership in `hammingWordSupport α` holds iff `α i ≠ 0`. -/
@[simp, grind =]
theorem mem_hammingWordSupport_iff {R : Type*} [Zero R] {n : ℕ} {α : Fin n → R} {i : Fin n} :
    i ∈ hammingWordSupport α ↔ α i ≠ 0 := by
  simp [hammingWordSupport]

/-- `hammingWordSupport` is an `R`-sublinear support map over any division ring `R`. -/
theorem isSublinearSupport_hammingWordSupport (R : Type*) [DivisionRing R] (n : ℕ) :
    IsSublinearSupport R (hammingWordSupport (R := R) (n := n)) := by
  refine ⟨by ext i; simp, fun α β i hi ↦ ?_, fun c β i hi ↦ ?_⟩
  · rw [Finset.mem_union, mem_hammingWordSupport_iff, mem_hammingWordSupport_iff]
    rw [mem_hammingWordSupport_iff, Pi.add_apply] at hi
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, add_zero])
  · rw [mem_hammingWordSupport_iff] at hi ⊢
    intro h0
    exact hi (by simp [h0])

/-- For `I : Finset (Fin n)`, the `R`-dimension of the Hamming support submodule `μ(I)` equals
`latticeRk I` (`= I.card`). -/
theorem finrank_supportSubmodule_hammingWordSupport {R : Type*} [DivisionRing R] {n : ℕ}
    (I : Finset (Fin n)) :
    Module.finrank R (supportSubmodule R hammingWordSupport
        (isSublinearSupport_hammingWordSupport R n) I) = latticeRk I := by
  classical
  rw [latticeRk_finset_fin]
  let e : supportSubmodule R hammingWordSupport (isSublinearSupport_hammingWordSupport R n) I ≃ₗ[R]
      (↥I → R) :=
    { toFun := fun x i ↦ x.1 i.1
      invFun := fun z ↦ ⟨fun i ↦ if hi : i ∈ I then z ⟨i, hi⟩ else 0, fun i hi ↦ by
        rw [mem_hammingWordSupport_iff] at hi
        by_contra hni
        simp [hni] at hi⟩
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i ∈ I
        · simp [hi]
        · have hx0 : x.1 i = 0 := by
            by_contra hne
            exact hi (x.2 (mem_hammingWordSupport_iff.mpr hne))
          simp [hi, hx0]
      right_inv := fun z ↦ by ext ⟨i, hi⟩; simp [hi]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Coordinate membership in `setSupport` under `hammingWordSupport`: `i ∈ λ(A)` iff some `α ∈ A`
has `α i ≠ 0`. -/
@[simp, grind =]
theorem mem_setSupport_hammingWordSupport_iff {R : Type*} [Zero R] {n : ℕ}
    {A : Set (Fin n → R)} {i : Fin n} :
    i ∈ setSupport (hasLatticeLength_finset_fin n) hammingWordSupport A ↔
      ∃ α ∈ A, α i ≠ 0 := by
  classical
  let hY := hasLatticeLength_finset_fin n
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ ∃ α ∈ A, α j ≠ 0
  have heq : setSupport hY hammingWordSupport A = J := by
    refine le_antisymm ((setSupport_le_iff hY hammingWordSupport).mpr fun α hα j hj ↦ ?_)
      fun j hj ↦ ?_
    · rw [mem_hammingWordSupport_iff] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, α, hα, hj⟩
    · obtain ⟨_, α, hα, hαj⟩ := Finset.mem_filter.mp hj
      exact le_setSupport_of_mem hY hammingWordSupport hα (mem_hammingWordSupport_iff.mpr hαj)
  rw [heq]
  simp [J]

/-- For a linear code `C`, `setSupport` under `hammingWordSupport` agrees with
`C.finsetCoordSupport`. -/
theorem setSupport_hammingWordSupport_eq_finsetCoordSupport {R : Type*} [Semiring R] {n : ℕ}
    (C : Submodule R (Fin n → R)) :
    setSupport (hasLatticeLength_finset_fin n) hammingWordSupport (C : Set (Fin n → R)) =
      C.finsetCoordSupport := by
  ext i
  simp

/-- Viewing `setSupport` under `hammingWordSupport` as a `Set (Fin n)` recovers
`Submodule.coordSupport`. -/
theorem coe_setSupport_hammingWordSupport_eq_coordSupport {R : Type*} [Semiring R] {n : ℕ}
    (C : Submodule R (Fin n → R)) :
    ↑(setSupport (hasLatticeLength_finset_fin n) hammingWordSupport
        (C : Set (Fin n → R))) = C.coordSupport := by
  rw [setSupport_hammingWordSupport_eq_finsetCoordSupport, Submodule.coe_finsetCoordSupport]

/-- A subcode `D ≤ C` is Hamming minimal in `C` if it is `σ`-minimal with respect to
`hammingWordSupport`. -/
def IsHammingMinimalIn {R : Type*} [DivisionRing R] {n : ℕ}
    (D C : Submodule R (Fin n → R)) : Prop :=
  IsSigmaMinimalSubcode (hasLatticeLength_finset_fin n) hammingWordSupport C D

/-- Definitional expansion of `IsHammingMinimalIn`. -/
theorem isHammingMinimalIn_def {R : Type*} [DivisionRing R] {n : ℕ}
    (D C : Submodule R (Fin n → R)) :
    IsHammingMinimalIn D C =
      IsSigmaMinimalSubcode (hasLatticeLength_finset_fin n) hammingWordSupport C D := by
  rfl

/-- Unfolding characterization of `IsHammingMinimalIn`. -/
@[simp, grind =]
theorem isHammingMinimalIn_iff {R : Type*} [DivisionRing R] {n : ℕ}
    {D C : Submodule R (Fin n → R)} :
    IsHammingMinimalIn D C ↔
      IsSigmaMinimalSubcode (hasLatticeLength_finset_fin n) hammingWordSupport C D := by
  rfl

/-- A subcode `D ≤ C` is Hamming maximal in `C` if it is `σ`-maximal with respect to
`hammingWordSupport`. -/
def IsHammingMaximalIn {R : Type*} [DivisionRing R] {n : ℕ}
    (D C : Submodule R (Fin n → R)) : Prop :=
  IsSigmaMaximalSubcode (hasLatticeLength_finset_fin n) hammingWordSupport C D

/-- Definitional expansion of `IsHammingMaximalIn`. -/
theorem isHammingMaximalIn_def {R : Type*} [DivisionRing R] {n : ℕ}
    (D C : Submodule R (Fin n → R)) :
    IsHammingMaximalIn D C =
      IsSigmaMaximalSubcode (hasLatticeLength_finset_fin n) hammingWordSupport C D := by
  rfl

/-- Unfolding characterization of `IsHammingMaximalIn`. -/
@[simp, grind =]
theorem isHammingMaximalIn_iff {R : Type*} [DivisionRing R] {n : ℕ}
    {D C : Submodule R (Fin n → R)} :
    IsHammingMaximalIn D C ↔
      IsSigmaMaximalSubcode (hasLatticeLength_finset_fin n) hammingWordSupport C D := by
  rfl

/-- A code `C` is `r`-minimal with respect to Hamming metric if it is `(σ, r)`-minimal under
`hammingWordSupport`. -/
def IsHammingMinimalCode {R : Type*} [DivisionRing R] {n : ℕ}
    (C : Submodule R (Fin n → R)) (r : ℕ) : Prop :=
  IsSigmaMinimalCode (hasLatticeLength_finset_fin n) hammingWordSupport C r

/-- Definitional expansion of `IsHammingMinimalCode`. -/
theorem isHammingMinimalCode_def {R : Type*} [DivisionRing R] {n : ℕ}
    (C : Submodule R (Fin n → R)) (r : ℕ) :
    IsHammingMinimalCode C r =
      IsSigmaMinimalCode (hasLatticeLength_finset_fin n) hammingWordSupport C r := by
  rfl

/-- Unfolding characterization of `IsHammingMinimalCode`. -/
@[simp, grind =]
theorem isHammingMinimalCode_iff {R : Type*} [DivisionRing R] {n : ℕ}
    {C : Submodule R (Fin n → R)} {r : ℕ} :
    IsHammingMinimalCode C r ↔
      IsSigmaMinimalCode (hasLatticeLength_finset_fin n) hammingWordSupport C r := by
  rfl

/-- Over any field `R`, `(σ, r)`-minimality under `hammingWordSupport` is equivalent to
`TauCeti.LinearCode.IsMinimalCode C r`. -/
theorem isSigmaMinimalCode_hammingWordSupport_iff_isMinimalCode {R : Type*} [Field R] {n : ℕ}
    (C : Submodule R (Fin n → R)) (r : ℕ) :
    IsSigmaMinimalCode (hasLatticeLength_finset_fin n) hammingWordSupport C r ↔
      TauCeti.LinearCode.IsMinimalCode C r := by
  rw [isSigmaMinimalCode_iff_forall_eq_of_setSupport_le (hasLatticeLength_finset_fin n)
    (isSublinearSupport_hammingWordSupport R n) finrank_supportSubmodule_hammingWordSupport,
    TauCeti.LinearCode.isMinimalCode_iff]
  refine forall₄_congr fun D B _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [← Finset.coe_subset, coe_setSupport_hammingWordSupport_eq_coordSupport,
    coe_setSupport_hammingWordSupport_eq_coordSupport]

private lemma row_linearIndependent_of_isGeneratorMatrix {R : Type*} [Field R] {k n : ℕ}
    {C : Submodule R (Fin n → R)} (hC : Module.finrank R C = k)
    {G : Matrix (Fin k) (Fin n) R} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    LinearIndependent R G.row := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hrank : G.rank = k := by rw [← Matrix.finrank_generatedBy, hgen, hC]
  rw [Matrix.rank_eq_finrank_span_row, eq_comm] at hrank
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank, ← hrank, Fintype.card_fin])

/-- Generator-matrix criterion for Hamming-minimal subcodes: for `C` of dimension `k` with
generator matrix `G` and `B ≤ R^k`, `B.map G.vecMulLinear` is Hamming minimal in `C` iff the
columns of `G` lying in `B.euclideanDual` span `B.euclideanDual`. -/
theorem isSigmaMinimalSubcode_hammingWordSupport_map_vecMulLinear_iff {R : Type*} [Field R]
    {k n : ℕ} {C : Submodule R (Fin n → R)} (hC : Module.finrank R C = k)
    {G : Matrix (Fin k) (Fin n) R} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G)
    (B : Submodule R (Fin k → R)) :
    IsSigmaMinimalSubcode (hasLatticeLength_finset_fin n) hammingWordSupport C
        (B.map G.vecMulLinear) ↔
      Submodule.span R ((B.euclideanDual : Set (Fin k → R)) ∩ Set.range G.col) =
        B.euclideanDual := by
  let hY := hasLatticeLength_finset_fin n
  let hσ := isSublinearSupport_hammingWordSupport R n
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hrow := row_linearIndependent_of_isGeneratorMatrix hC hG
  have hinj : Function.Injective G.vecMulLinear := by
    intro u v huv
    have h0 : Matrix.vecMul (u - v) G = 0 := by
      change G.vecMulLinear (u - v) = 0
      rw [map_sub, huv, sub_self]
    have hlin : ∑ i : Fin k, (u - v) i • G.row i = 0 := by
      ext j
      simpa only [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] using congrFun h0 j
    exact funext fun i ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hrow (u - v) hlin i)
  let D := B.map G.vecMulLinear
  have hDC : D ≤ C := by
    rw [← hgen, Matrix.generatedBy_def]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  rw [isSigmaMinimalSubcode_iff_inf_supportSubmodule_eq hY hσ
    finrank_supportSubmodule_hammingWordSupport hDC]
  let W := Submodule.span R ((B.euclideanDual : Set (Fin k → R)) ∩ Set.range G.col)
  have hmem_mu : ∀ γ : Fin k → R,
      G.vecMulLinear γ ∈ supportSubmodule R hammingWordSupport hσ
        (setSupport hY hammingWordSupport (D : Set (Fin n → R))) ↔
        γ ∈ W.euclideanDual := by
    intro γ
    rw [mem_supportSubmodule_iff, Finset.subset_iff, Submodule.mem_euclideanDual_span]
    constructor
    · intro h x ⟨hxB, j, hcol⟩
      subst hcol
      have hall : ∀ b ∈ B, (G.vecMulLinear b) j = 0 := fun b hb ↦ by
        change b ⬝ᵥ G.col j = 0
        exact Submodule.mem_euclideanDual.mp hxB b hb
      have h0 : (G.vecMulLinear γ) j = 0 := by
        by_contra hne
        obtain ⟨d, hdD, hdj⟩ :=
          mem_setSupport_hammingWordSupport_iff.mp (h (mem_hammingWordSupport_iff.mpr hne))
        obtain ⟨b, hbB, rfl⟩ := hdD
        exact hdj (hall b hbB)
      change γ ⬝ᵥ G.col j = 0 at h0
      rwa [dotProduct_comm] at h0
    · intro h j hj
      rw [mem_hammingWordSupport_iff] at hj
      rw [mem_setSupport_hammingWordSupport_iff]
      by_contra hall
      push Not at hall
      have hcolB : G.col j ∈ B.euclideanDual := by
        rw [Submodule.mem_euclideanDual]
        intro b hb
        exact hall (G.vecMulLinear b) ⟨b, hb, rfl⟩
      have h0 : G.col j ⬝ᵥ γ = 0 := h ⟨hcolB, j, rfl⟩
      have h0' : G.vecMulLinear γ j = 0 := by
        change γ ⬝ᵥ G.col j = 0
        rwa [dotProduct_comm]
      exact hj h0'
  have hinf_eq : C ⊓ supportSubmodule R hammingWordSupport hσ
      (setSupport hY hammingWordSupport (D : Set (Fin n → R))) =
      W.euclideanDual.map G.vecMulLinear := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_map]
    constructor
    · rintro ⟨hxC, hxmu⟩
      rw [← hgen, Matrix.generatedBy_def, LinearMap.mem_range] at hxC
      obtain ⟨γ, rfl⟩ := hxC
      exact ⟨γ, (hmem_mu γ).mp hxmu, rfl⟩
    · rintro ⟨γ, hγW, rfl⟩
      refine ⟨?_, (hmem_mu γ).mpr hγW⟩
      rw [← hgen, Matrix.generatedBy_def]
      exact ⟨γ, rfl⟩
  rw [hinf_eq, Submodule.map_injective_of_injective hinj |>.eq_iff]
  constructor
  · intro hWB
    have hdual := congrArg Submodule.euclideanDual hWB
    simpa [Submodule.euclideanDual_euclideanDual] using hdual
  · intro hWB
    simpa [Submodule.euclideanDual_euclideanDual] using congrArg Submodule.euclideanDual hWB

/-- Generator-matrix criterion for `r`-minimal Hamming-metric codes: for `C` of dimension `k` with
generator matrix `G` and `r ≤ k`, `C` is `(σ, r)`-minimal under `hammingWordSupport` iff
`Set.range G.col` is a cutting `r`-blocking set of `Fin k → R`. -/
theorem isSigmaMinimalCode_hammingWordSupport_iff_isCuttingBlockingSet {R : Type*} [Field R]
    {k n : ℕ} {C : Submodule R (Fin n → R)} (hC : Module.finrank R C = k)
    {G : Matrix (Fin k) (Fin n) R} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G)
    {r : ℕ} (hr : r ≤ k) :
    IsSigmaMinimalCode (hasLatticeLength_finset_fin n) hammingWordSupport C r ↔
      IsCuttingBlockingSet R (Set.range G.col) r := by
  have hrow := row_linearIndependent_of_isGeneratorMatrix hC hG
  rw [isSigmaMinimalCode_hammingWordSupport_iff_isMinimalCode,
    hG.isMinimalCode_iff_isStrongBlockingSet_cols hrow r,
    isCuttingBlockingSet_iff_isStrongBlockingSet (by rw [Module.finrank_fin_fun]; exact hr)]

end HammingExample

/-! ### General finite Cartesian products of lattice-supported modules -/

section ProductExample

private lemma injOn_sum_latticeRk_of_isChain {Λ : Type*} [Fintype Λ]
    {Q : Λ → Type*} [∀ i, PartialOrder (Q i)] {w : Λ → ℕ}
    (hQ : ∀ i, HasLatticeLength (Q i) (w i)) {I : Set (∀ i, Q i)}
    (hI : IsChain (· ≤ ·) I) :
    Set.InjOn (fun g : ∀ i, Q i ↦ ∑ i : Λ, latticeRk (g i)) I := by
  intro a ha b hb hsum
  have hle_eq : ∀ {u v : ∀ i, Q i}, u ≤ v →
      ∑ i : Λ, latticeRk (u i) = ∑ i : Λ, latticeRk (v i) → u = v := by
    intro u v huv heq
    have hrk_eq : ∀ i ∈ Finset.univ, latticeRk (u i) = latticeRk (v i) :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ latticeRk_mono (hQ i) (huv i)).mp heq
    ext i
    exact eq_of_le_of_latticeRk_le (hQ i) (huv i) (hrk_eq i (Finset.mem_univ i)).ge
  rcases hI.total ha hb with hab | hba
  · exact hle_eq hab hsum
  · exact (hle_eq hba hsum.symm).symm

private lemma exists_chain_pi_ncard {Λ : Type*} [Fintype Λ]
    {Q : Λ → Type*} [∀ i, PartialOrder (Q i)] (c : Λ → ℕ) (g : ∀ i, Q i)
    (hI : ∀ i, ∃ I : Set (Q i),
      IsChain (· ≤ ·) I ∧ IsGreatest I (g i) ∧ I.Finite ∧ I.ncard = c i + 1) :
    ∃ J : Set (∀ i, Q i),
      IsChain (· ≤ ·) J ∧ IsGreatest J g ∧ J.Finite ∧ J.ncard = (∑ i, c i) + 1 := by
  classical
  suffices ∀ s : Finset Λ, ∃ J : Set (∀ i, Q i),
      IsChain (· ≤ ·) J ∧ IsGreatest J g ∧ J.Finite ∧
        (∀ f ∈ J, ∀ i ∉ s, f i = g i) ∧ J.ncard = (∑ i ∈ s, c i) + 1 by
    obtain ⟨J, hJc, hJg, hJf, _, hJcard⟩ := this Finset.univ
    exact ⟨J, hJc, hJg, hJf, hJcard⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{g}, Set.subsingleton_singleton.isChain, isGreatest_singleton,
      Set.finite_singleton g, fun f hf _ _ ↦ by rw [Set.mem_singleton_iff.mp hf],
      by simp⟩
  | @insert a s ha ih =>
    obtain ⟨J', hJ'c, hJ'max, hJ'fin, hJ'out, hJ'card⟩ := ih
    obtain ⟨Ia, hIac, hIamax, hIafin, hIacard⟩ := hI a
    have hJ'ne : J'.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Set.ncard_empty] at hJ'card
      omega
    obtain ⟨b, hbmin⟩ := hJ'c.exists_isLeast hJ'fin hJ'ne
    have hba : b a = g a := hJ'out b hbmin.1 a ha
    let φ : Q a → (∀ i, Q i) := Function.update b a
    have hφ_inj : Function.Injective φ := Function.update_injective b a
    have hφ_mono : Monotone φ := fun x y hxy i ↦ by
      by_cases hia : i = a
      · subst hia; simpa [φ] using hxy
      · simp [φ, hia]
    have hcross : ∀ x ∈ Ia, ∀ f ∈ J', φ x ≤ f := fun x hx f hf i ↦ by
      by_cases hia : i = a
      · subst hia
        simp only [φ, Function.update_self, hJ'out f hf i ha]
        exact hIamax.2 hx
      · simp only [φ, Function.update_of_ne hia]
        exact hbmin.2 hf i
    let J : Set (∀ i, Q i) := (φ '' Ia) ∪ J'
    have hJc : IsChain (· ≤ ·) J := by
      rintro u (⟨x, hx, rfl⟩ | hu) v (⟨y, hy, rfl⟩ | hv) huv
      · exact (hIac.total hx hy).imp (fun h ↦ hφ_mono h) (fun h ↦ hφ_mono h)
      · exact Or.inl (hcross x hx v hv)
      · exact Or.inr (hcross y hy u hu)
      · exact hJ'c hu hv huv
    have hJmax : IsGreatest J g :=
      ⟨Or.inr hJ'max.1, by
        rintro u (⟨x, hx, rfl⟩ | hu)
        · exact hcross x hx g hJ'max.1
        · exact hJ'max.2 hu⟩
    have hJfin : J.Finite := (hIafin.image φ).union hJ'fin
    have hJout : ∀ f ∈ J, ∀ i ∉ insert a s, f i = g i := by
      rintro f (⟨x, _, rfl⟩ | hf) i hi
      · rw [Finset.mem_insert, not_or] at hi
        simp only [φ, Function.update_of_ne hi.1]
        exact hJ'out b hbmin.1 i hi.2
      · exact hJ'out f hf i (fun his ↦ hi (Finset.mem_insert_of_mem his))
    have hinter : (φ '' Ia) ∩ J' = {b} := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨x, _, rfl⟩, hfJ'⟩
        have hxa : x = g a := by simpa [φ] using hJ'out (φ x) hfJ' a ha
        rw [hxa, ← hba]
        exact Function.update_eq_self a b
      · intro hf
        rw [hf]
        exact ⟨⟨g a, hIamax.1, by simp only [φ, ← hba, Function.update_eq_self]⟩, hbmin.1⟩
    have hcard := Set.ncard_union_add_ncard_inter (φ '' Ia) J' (hIafin.image φ) hJ'fin
    rw [hinter, Set.ncard_singleton, Set.ncard_image_of_injective Ia hφ_inj,
      hIacard, hJ'card] at hcard
    refine ⟨J, hJc, hJmax, hJfin, hJout, ?_⟩
    change J.ncard + 1 = (c a + 1) + ((∑ i ∈ s, c i) + 1) at hcard
    rw [Finset.sum_insert ha]
    omega

/-- If each `Q i` (`i : Λ`) has lattice length `w i`, then the product poset `∀ i : Λ, Q i` has
lattice length `∑ i : Λ, w i`. -/
theorem hasLatticeLength_pi {Λ : Type*} [Fintype Λ]
    {Q : Λ → Type*} [∀ i, PartialOrder (Q i)] {w : Λ → ℕ}
    (hQ : ∀ i, HasLatticeLength (Q i) (w i)) :
    HasLatticeLength (∀ i : Λ, Q i) (∑ i : Λ, w i) := by
  refine ⟨fun I hI ↦ ?_, ?_⟩
  · have hmaps : Set.MapsTo (fun g : ∀ i, Q i ↦ ∑ i : Λ, latticeRk (g i)) I
        (Finset.range ((∑ i : Λ, w i) + 1) : Set ℕ) := fun g _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ ↦ latticeRk_le_length (hQ i) (g i))
    have hinj := injOn_sum_latticeRk_of_isChain hQ hI
    have hfin : I.Finite :=
      ((Finset.finite_toSet _).subset hmaps.image_subset).of_finite_image hinj
    refine ⟨hfin, ?_⟩
    calc I.ncard
        ≤ (Finset.range ((∑ i : Λ, w i) + 1) : Set ℕ).ncard :=
          Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
      _ = (∑ i : Λ, w i) + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  · have hex : ∀ i : Λ, ∃ g_i : Q i, ∃ I : Set (Q i),
        IsChain (· ≤ ·) I ∧ IsGreatest I g_i ∧ I.Finite ∧ I.ncard = w i + 1 := fun i ↦ by
      obtain ⟨I, hIc, hIfin, hIcard⟩ := (hQ i).2
      have hIne : I.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Set.ncard_empty] at hIcard
        omega
      obtain ⟨g_i, hg_i⟩ := hIc.exists_isGreatest hIfin hIne
      exact ⟨g_i, I, hIc, hg_i, hIfin, hIcard⟩
    choose g hg using hex
    obtain ⟨J, hJc, _, hJfin, hJcard⟩ := exists_chain_pi_ncard w g hg
    exact ⟨J, hJc, hJfin, hJcard⟩

/-- On a finite product `∀ i : Λ, Q i` of finite-length posets, `latticeRk` is additive across
coordinates. -/
theorem latticeRk_pi {Λ : Type*} [Fintype Λ]
    {Q : Λ → Type*} [∀ i, PartialOrder (Q i)] {w : Λ → ℕ}
    (hQ : ∀ i, HasLatticeLength (Q i) (w i)) (g : ∀ i : Λ, Q i) :
    latticeRk g = ∑ i : Λ, latticeRk (g i) := by
  have hY := hasLatticeLength_pi hQ
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hImax, _, hIcard⟩ := exists_chain_ncard_eq_latticeRk_add_one hY g
    have hmaps : Set.MapsTo (fun x : ∀ i, Q i ↦ ∑ i : Λ, latticeRk (x i)) I
        (Finset.range ((∑ i : Λ, latticeRk (g i)) + 1) : Set ℕ) := fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le
        (Finset.sum_le_sum fun i _ ↦ latticeRk_mono (hQ i) (hImax.2 hx i))
    have hle := Set.ncard_le_ncard_of_injOn _ hmaps (injOn_sum_latticeRk_of_isChain hQ hI)
      (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at hle
    omega
  · obtain ⟨J, hJc, hJmax, hJfin, hJcard⟩ := exists_chain_pi_ncard
      (fun i ↦ latticeRk (g i)) g fun i ↦ exists_chain_ncard_eq_latticeRk_add_one (hQ i) (g i)
    have hbdd : BddAbove {k : ℕ | ∃ I : Set (∀ i, Q i),
        IsChain (· ≤ ·) I ∧ IsGreatest I g ∧ I.Finite ∧ I.ncard = k + 1} :=
      ⟨∑ i, w i, fun _ ⟨I, hIc, _, _, _⟩ ↦ by have := (hY.1 I hIc).2; omega⟩
    rw [latticeRk_def]
    exact le_csSup hbdd ⟨J, hJc, hJmax, hJfin, hJcard⟩

/-- Coordinatewise support map `(ξ i (α i))_i` on a product `∀ i : Λ, P i`. -/
def piSupport {Λ : Type*} {P Q : Λ → Type*} (ξ : ∀ i : Λ, P i → Q i)
    (α : ∀ i : Λ, P i) : ∀ i : Λ, Q i :=
  fun i ↦ ξ i (α i)

/-- Definitional expansion of `piSupport`. -/
theorem piSupport_def {Λ : Type*} {P Q : Λ → Type*} (ξ : ∀ i : Λ, P i → Q i) :
    piSupport ξ = fun α i ↦ ξ i (α i) := by
  rfl

/-- Coordinate evaluation of `piSupport`. -/
@[simp, grind =]
theorem piSupport_apply {Λ : Type*} {P Q : Λ → Type*} (ξ : ∀ i : Λ, P i → Q i)
    (α : ∀ i : Λ, P i) (i : Λ) :
    piSupport ξ α i = ξ i (α i) := by
  rfl

/-- If each `ξ i` is `R`-sublinear, then `piSupport ξ` is `R`-sublinear. -/
theorem isSublinearSupport_piSupport {Λ : Type*} {R : Type*} [DivisionRing R]
    {P Q : Λ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Lattice (Q i)] [∀ i, OrderBot (Q i)]
    {ξ : ∀ i : Λ, P i → Q i} (hξ : ∀ i, IsSublinearSupport R (ξ i)) :
    IsSublinearSupport R (piSupport ξ) := by
  exact ⟨funext fun i ↦ (hξ i).1,
    fun α β i ↦ (hξ i).2.1 (α i) (β i),
    fun c β i ↦ (hξ i).2.2 c (β i)⟩

/-- The support submodule `μ(y)` of `piSupport ξ` decomposes as the product of the coordinate
support submodules. -/
theorem supportSubmodule_piSupport_eq_pi {Λ : Type*} {R : Type*} [DivisionRing R]
    {P Q : Λ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Lattice (Q i)] [∀ i, OrderBot (Q i)]
    {ξ : ∀ i : Λ, P i → Q i} (hξ : ∀ i, IsSublinearSupport R (ξ i))
    (y : ∀ i : Λ, Q i) :
    supportSubmodule R (piSupport ξ) (isSublinearSupport_piSupport hξ) y =
      Submodule.pi Set.univ fun i ↦ supportSubmodule R (ξ i) (hξ i) (y i) := by
  ext α
  simp [Submodule.mem_pi, Pi.le_def]

private lemma finrank_submodule_pi_univ {Λ : Type*} [Fintype Λ] {R : Type*} [DivisionRing R]
    {P : Λ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, FiniteDimensional R (P i)] (M : ∀ i : Λ, Submodule R (P i)) :
    Module.finrank R (Submodule.pi Set.univ M) = ∑ i : Λ, Module.finrank R (M i) := by
  let e : Submodule.pi Set.univ M ≃ₗ[R] (∀ i : Λ, M i) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun z ↦ ⟨fun i ↦ (z i).1, fun i _ ↦ (z i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype R]

/-- Ambient dimension identity for finite products of `w i`-dimensional `R`-modules. -/
theorem finrank_pi_eq_sum {Λ : Type*} [Fintype Λ] {R : Type*} [DivisionRing R]
    {P : Λ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, FiniteDimensional R (P i)] {w : Λ → ℕ}
    (hP : ∀ i, Module.finrank R (P i) = w i) :
    Module.finrank R (∀ i : Λ, P i) = ∑ i : Λ, w i := by
  rw [Module.finrank_pi_fintype R]
  exact Finset.sum_congr rfl fun i _ ↦ hP i

/-- If each coordinate support satisfies `dim_R(η_i(y_i)) = rk(y_i)`, then `piSupport ξ` satisfies
`dim_R(μ(y)) = rk(y)`. -/
theorem finrank_supportSubmodule_piSupport {Λ : Type*} [Finite Λ] {R : Type*} [DivisionRing R]
    {P Q : Λ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, FiniteDimensional R (P i)] [∀ i, Lattice (Q i)] [∀ i, OrderBot (Q i)]
    {w : Λ → ℕ} (hQ : ∀ i, HasLatticeLength (Q i) (w i))
    {ξ : ∀ i : Λ, P i → Q i} (hξ : ∀ i, IsSublinearSupport R (ξ i))
    (hμ : ∀ i (y : Q i), Module.finrank R (supportSubmodule R (ξ i) (hξ i) y) = latticeRk y)
    (y : ∀ i : Λ, Q i) :
    Module.finrank R
        (supportSubmodule R (piSupport ξ) (isSublinearSupport_piSupport hξ) y) =
      latticeRk y := by
  cases nonempty_fintype Λ
  rw [supportSubmodule_piSupport_eq_pi hξ, finrank_submodule_pi_univ, latticeRk_pi hQ]
  exact Finset.sum_congr rfl fun i _ ↦ hμ i (y i)

/-- Coordinate evaluation of `setSupport` under `piSupport ξ` equals the coordinate `setSupport`
of the projected subset. -/
theorem setSupport_piSupport_apply {Λ : Type*} [Fintype Λ]
    {P Q : Λ → Type*} [∀ i, Lattice (Q i)] [∀ i, OrderBot (Q i)]
    {w : Λ → ℕ} (hQ : ∀ i, HasLatticeLength (Q i) (w i))
    (ξ : ∀ i : Λ, P i → Q i) (B : Set (∀ i : Λ, P i)) (i : Λ) :
    setSupport (hasLatticeLength_pi hQ) (piSupport ξ) B i =
      setSupport (hQ i) (ξ i) ((fun β : ∀ j : Λ, P j ↦ β i) '' B) := by
  let hY := hasLatticeLength_pi hQ
  let z : ∀ j : Λ, Q j := fun j ↦ setSupport (hQ j) (ξ j) ((fun β : ∀ k : Λ, P k ↦ β j) '' B)
  have heq : setSupport hY (piSupport ξ) B = z := by
    refine le_antisymm ((setSupport_le_iff hY (piSupport ξ)).mpr fun β hβ j ↦ ?_) fun j ↦ ?_
    · exact le_setSupport_of_mem (hQ j) (ξ j) ⟨β, hβ, rfl⟩
    · refine (setSupport_le_iff (hQ j) (ξ j)).mpr ?_
      rintro _ ⟨β, hβ, rfl⟩
      exact le_setSupport_of_mem hY (piSupport ξ) hβ j
  exact congrFun heq i

private lemma image_eval_submodule_pi_univ {Λ : Type*} {R : Type*} [Semiring R]
    {P : Λ → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    (D : ∀ i : Λ, Submodule R (P i)) (i : Λ) :
    (fun β : ∀ j : Λ, P j ↦ β i) '' (Submodule.pi Set.univ D : Set (∀ j : Λ, P j)) =
      (D i : Set (P i)) := by
  classical
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact hβ i
  · intro hx
    refine ⟨Pi.single i x, fun j ↦ ?_, Pi.single_eq_same i x⟩
    by_cases hji : j = i
    · subst hji; simpa using hx
    · rw [Pi.single_eq_of_ne hji]; exact (D j).zero_mem

/-- Product subcode minimality characterization: a submodule `B ≤ ∏_i C_i` is `σ`-minimal in
`∏_i C_i` under `piSupport ξ` if and only if `B = ∏_i D_i` for a family of coordinatewise
`ξ_i`-minimal subcodes `D_i ≤ C_i`. -/
theorem isSigmaMinimalSubcode_pi_iff {Λ : Type*} [Fintype Λ] {R : Type*} [DivisionRing R]
    {P Q : Λ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, FiniteDimensional R (P i)] [∀ i, Lattice (Q i)] [∀ i, OrderBot (Q i)]
    {w : Λ → ℕ} (hQ : ∀ i, HasLatticeLength (Q i) (w i))
    {ξ : ∀ i : Λ, P i → Q i} (hξ : ∀ i, IsSublinearSupport R (ξ i))
    (hμ : ∀ i (y : Q i), Module.finrank R (supportSubmodule R (ξ i) (hξ i) y) = latticeRk y)
    (C : ∀ i : Λ, Submodule R (P i)) {B : Submodule R (∀ i : Λ, P i)}
    (hBM : B ≤ Submodule.pi Set.univ C) :
    IsSigmaMinimalSubcode (hasLatticeLength_pi hQ) (piSupport ξ) (Submodule.pi Set.univ C) B ↔
      ∃ D : ∀ i : Λ, Submodule R (P i),
        (∀ i, IsSigmaMinimalSubcode (hQ i) (ξ i) (C i) (D i)) ∧
          B = Submodule.pi Set.univ D := by
  let hY := hasLatticeLength_pi hQ
  let hσ := isSublinearSupport_piSupport hξ
  let hμ_pi := finrank_supportSubmodule_piSupport hQ hξ hμ
  rw [isSigmaMinimalSubcode_iff_inf_supportSubmodule_eq hY hσ hμ_pi hBM]
  constructor
  · intro hinf
    let yB := setSupport hY (piSupport ξ) (B : Set (∀ i : Λ, P i))
    let D : ∀ i : Λ, Submodule R (P i) := fun i ↦
      C i ⊓ supportSubmodule R (ξ i) (hξ i) (yB i)
    have hBeq : B = Submodule.pi Set.univ D := by
      rw [← hinf, supportSubmodule_piSupport_eq_pi hξ]
      ext β
      simp [D, yB, Submodule.mem_pi, forall_and]
    refine ⟨D, fun i ↦ ?_, hBeq⟩
    rw [isSigmaMinimalSubcode_iff_inf_supportSubmodule_eq (hQ i) (hξ i) (hμ i) inf_le_left]
    have hyBi : yB i = setSupport (hQ i) (ξ i) (D i : Set (P i)) := by
      rw [show yB i = setSupport hY (piSupport ξ) (B : Set _) i from rfl,
        setSupport_piSupport_apply, hBeq, image_eval_submodule_pi_univ]
    rw [← hyBi]
  · rintro ⟨D, hD, rfl⟩
    rw [supportSubmodule_piSupport_eq_pi hξ]
    ext β
    simp only [Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    have hDi : ∀ i : Λ, C i ⊓ supportSubmodule R (ξ i) (hξ i)
        (setSupport hY (piSupport ξ)
          (Submodule.pi Set.univ D : Set (∀ j : Λ, P j)) i) = D i := fun i ↦ by
      rw [setSupport_piSupport_apply, image_eval_submodule_pi_univ]
      exact (isSigmaMinimalSubcode_iff_inf_supportSubmodule_eq (hQ i) (hξ i) (hμ i) (hD i).1).mp
        (hD i)
    exact ⟨fun h i ↦ by rw [← hDi i]; exact ⟨h.1 i, h.2 i⟩, fun h ↦
      ⟨fun i ↦ (Submodule.mem_inf.mp (hDi i ▸ h i)).1,
        fun i ↦ (Submodule.mem_inf.mp (hDi i ▸ h i)).2⟩⟩

/-- Product code `(σ, r)`-minimality characterization: for `1 ≤ r` and
`r + 1 ≤ dim_R (∏_i C_i)`, the product code `∏_i C_i` is `(σ, r)`-minimal under `piSupport ξ`
if and only if there exists `l : Λ` such that `C l` is `(ξ_l, r)`-minimal and `C i = ⊥` for all
`i ≠ l`. -/
theorem isSigmaMinimalCode_pi_iff {Λ : Type*} [Fintype Λ] {R : Type*} [DivisionRing R]
    {P Q : Λ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, FiniteDimensional R (P i)] [∀ i, Lattice (Q i)] [∀ i, OrderBot (Q i)]
    {w : Λ → ℕ} (hQ : ∀ i, HasLatticeLength (Q i) (w i))
    {ξ : ∀ i : Λ, P i → Q i} (hξ : ∀ i, IsSublinearSupport R (ξ i))
    (hμ : ∀ i (y : Q i), Module.finrank R (supportSubmodule R (ξ i) (hξ i) y) = latticeRk y)
    (C : ∀ i : Λ, Submodule R (P i)) {r : ℕ} (hr1 : 1 ≤ r)
    (hrM : r + 1 ≤ Module.finrank R (Submodule.pi Set.univ C)) :
    IsSigmaMinimalCode (hasLatticeLength_pi hQ) (piSupport ξ) (Submodule.pi Set.univ C) r ↔
      ∃ l : Λ, IsSigmaMinimalCode (hQ l) (ξ l) (C l) r ∧ ∀ i : Λ, i ≠ l → C i = ⊥ := by
  classical
  let hY := hasLatticeLength_pi hQ
  let hσ := isSublinearSupport_piSupport hξ
  let hμ_pi := finrank_supportSubmodule_piSupport hQ hξ hμ
  let M := Submodule.pi Set.univ C
  change r + 1 ≤ Module.finrank R M at hrM
  constructor
  · intro hMr
    have hM1 : IsSigmaMinimalCode hY (piSupport ξ) M 1 :=
      isSigmaMinimalCode_of_le hY hσ hμ_pi (by omega : r < Module.finrank R M) hMr hr1
    have hex_ne : ∃ l : Λ, C l ≠ ⊥ := by
      by_contra hall
      push Not at hall
      have hMdim : Module.finrank R M = 0 := by
        rw [finrank_submodule_pi_univ]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, finrank_bot]
      omega
    obtain ⟨l, hCl_ne⟩ := hex_ne
    have hother_bot : ∀ i : Λ, i ≠ l → C i = ⊥ := by
      intro i hil
      by_contra hCi_ne
      obtain ⟨u, huC, hu0⟩ := (Submodule.ne_bot_iff _).mp hCl_ne
      obtain ⟨v, hvC, hv0⟩ := (Submodule.ne_bot_iff _).mp hCi_ne
      let x₁ : ∀ j : Λ, P j := Pi.single l u
      let x₂ : ∀ j : Λ, P j := Pi.single i v
      let x : ∀ j : Λ, P j := x₁ + x₂
      have hx₁M : x₁ ∈ M := fun j _ ↦ by
        by_cases hjl : j = l
        · subst hjl; simpa [x₁] using huC
        · simp [x₁, hjl]
      have hx₂M : x₂ ∈ M := fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simpa [x₂] using hvC
        · simp [x₂, hji]
      have hxM : x ∈ M := M.add_mem hx₁M hx₂M
      have hxl : x l = u := by
        simp [x, x₁, x₂, Pi.single_eq_of_ne hil.symm]
      have hxi : x i = v := by
        simp [x, x₁, x₂, Pi.single_eq_of_ne hil]
      have hx0 : x ≠ 0 := fun h0 ↦ hu0 (hxl ▸ congrFun h0 l)
      have hBM : (R ∙ x) ≤ M := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxM)
      have hBmin := hM1 (R ∙ x) hBM (finrank_span_singleton hx0)
      obtain ⟨D, _, hBeq⟩ := (isSigmaMinimalSubcode_pi_iff hQ hξ hμ C hBM).mp hBmin
      have hxmem : x ∈ Submodule.pi Set.univ D := hBeq ▸ Submodule.mem_span_singleton_self x
      have hx₁D : x₁ ∈ Submodule.pi Set.univ D := fun j _ ↦ by
        by_cases hjl : j = l
        · subst hjl
          simpa [x₁, hxl] using hxmem j (Set.mem_univ j)
        · simp [x₁, hjl]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hBeq.symm ▸ hx₁D)
      have hcl : c • u = u := by
        have h := congrFun hc l
        simpa [x₁, hxl] using h
      have hci : c • v = 0 := by
        have h := congrFun hc i
        simpa [x₁, hxi, Pi.single_eq_of_ne hil] using h
      have hc0 : c ≠ 0 := fun h0 ↦ hu0 (by simpa [h0] using hcl.symm)
      exact hv0 ((smul_eq_zero.mp hci).resolve_left hc0)
    refine ⟨l, fun Dl hDlC hDl_dim ↦ ?_, hother_bot⟩
    let ι_l : P l →ₗ[R] (∀ j : Λ, P j) := LinearMap.single R P l
    have hι_inj : Function.Injective ι_l := Pi.single_injective l
    let B : Submodule R (∀ j : Λ, P j) := Dl.map ι_l
    have hBM : B ≤ M := by
      rintro _ ⟨v, hvDl, rfl⟩ j -
      by_cases hjl : j = l
      · subst hjl; simpa [ι_l] using hDlC hvDl
      · simp [ι_l, hjl]
    have hBdim : Module.finrank R B = r := by
      rw [← hDl_dim]
      exact (Submodule.equivMapOfInjective ι_l hι_inj Dl).finrank_eq.symm
    obtain ⟨D, hDmin, hBeq⟩ := (isSigmaMinimalSubcode_pi_iff hQ hξ hμ C hBM).mp (hMr B hBM hBdim)
    have hDl_eq : Dl = D l := by
      ext v
      constructor
      · intro hv
        have hmem : ι_l v ∈ Submodule.pi Set.univ D := hBeq ▸ ⟨v, hv, rfl⟩
        simpa [ι_l] using hmem l (Set.mem_univ l)
      · intro hv
        have hmem : ι_l v ∈ B := by
          rw [hBeq]
          intro j _
          by_cases hjl : j = l
          · subst hjl; simpa [ι_l] using hv
          · simp [ι_l, hjl]
        obtain ⟨u, huDl, huv⟩ := hmem
        exact hι_inj huv ▸ huDl
    exact hDl_eq ▸ hDmin l
  · rintro ⟨l, hCl_min, hother_bot⟩ B hBM hBr
    let ι_l : P l →ₗ[R] (∀ j : Λ, P j) := LinearMap.single R P l
    have hι_inj : Function.Injective ι_l := Pi.single_injective l
    have hmap_proj : ∀ N : Submodule R (∀ j : Λ, P j), N ≤ M →
        (N.map (LinearMap.proj l)).map ι_l = N := by
      intro N hNM
      have hzero : ∀ β ∈ N, ∀ j : Λ, j ≠ l → β j = 0 := fun β hβ j hjl ↦ by
        have hmem : β j ∈ C j := hNM hβ j (Set.mem_univ j)
        rwa [hother_bot j hjl, Submodule.mem_bot] at hmem
      ext β
      simp only [Submodule.mem_map, LinearMap.proj_apply]
      constructor
      · rintro ⟨_, ⟨γ, hγN, rfl⟩, rfl⟩
        have heq : ι_l (γ l) = γ := by
          ext j
          by_cases hjl : j = l
          · subst hjl; simp [ι_l]
          · simp [ι_l, hjl, hzero γ hγN j hjl]
        rw [heq]
        exact hγN
      · intro hβN
        refine ⟨β l, ⟨β, hβN, rfl⟩, ?_⟩
        ext j
        by_cases hjl : j = l
        · subst hjl; simp [ι_l]
        · simp [ι_l, hjl, hzero β hβN j hjl]
    let Dl := B.map (LinearMap.proj l)
    have hDlC : Dl ≤ C l := by
      rintro _ ⟨β, hβB, rfl⟩
      exact hBM hβB l (Set.mem_univ l)
    have hB_eq : Dl.map ι_l = B := hmap_proj B hBM
    have hDl_dim : Module.finrank R Dl = r := by
      have h := (Submodule.equivMapOfInjective ι_l hι_inj Dl).finrank_eq
      rw [hB_eq, hBr] at h
      exact h
    have hDl_min := hCl_min Dl hDlC hDl_dim
    refine ⟨hBM, fun B' hB'M hB'B hle ↦ ?_⟩
    let Dl' := B'.map (LinearMap.proj l)
    have hDl'C : Dl' ≤ C l := by
      rintro _ ⟨β, hβB', rfl⟩
      exact hB'M hβB' l (Set.mem_univ l)
    have hB'_eq : Dl'.map ι_l = B' := hmap_proj B' hB'M
    have hDl'_dim : Module.finrank R Dl' = Module.finrank R Dl := by
      have h1 := (Submodule.equivMapOfInjective ι_l hι_inj Dl').finrank_eq
      have h2 := (Submodule.equivMapOfInjective ι_l hι_inj Dl).finrank_eq
      rw [hB'_eq] at h1
      rw [hB_eq] at h2
      omega
    have himg_proj : ∀ N : Submodule R (∀ j : Λ, P j),
        (fun β : ∀ j : Λ, P j ↦ β l) '' (N : Set (∀ j : Λ, P j)) =
          (N.map (LinearMap.proj l) : Set (P l)) := fun N ↦ by
      ext v; simp
    have hle_l : setSupport (hQ l) (ξ l) (Dl' : Set (P l)) ≤
        setSupport (hQ l) (ξ l) (Dl : Set (P l)) := by
      have h := hle l
      rwa [setSupport_piSupport_apply, setSupport_piSupport_apply, himg_proj, himg_proj] at h
    have heq_l := hDl_min.2 Dl' hDl'C hDl'_dim hle_l
    ext i
    rw [setSupport_piSupport_apply (hQ := hQ), setSupport_piSupport_apply (hQ := hQ)]
    by_cases hil : i = l
    · subst hil
      rwa [himg_proj, himg_proj]
    · have himg_zero : ∀ N : Submodule R (∀ j : Λ, P j), N ≤ M →
          (fun β : ∀ j : Λ, P j ↦ β i) '' (N : Set (∀ j : Λ, P j)) = {0} := fun N hNM ↦ by
        ext v
        simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
        refine ⟨?_, fun hv ↦ ⟨0, N.zero_mem, hv.symm⟩⟩
        rintro ⟨β, hβ, rfl⟩
        have hmem : β i ∈ C i := hNM hβ i (Set.mem_univ i)
        rwa [hother_bot i hil, Submodule.mem_bot] at hmem
      rw [himg_zero B' hB'M, himg_zero B hBM]

end ProductExample

/-! ### Sum-rank metric support on $\prod_{i=1}^t \mathbb{E}^{w_i}$ -/

section SumRankExample

/-- The product lattice `∀ i : Fin t, Submodule F (Fin (w i) → F)` of block subspaces has lattice
length `∑ i : Fin t, w i`. -/
theorem hasLatticeLength_sumRank (F : Type*) [DivisionRing F] {t : ℕ} (w : Fin t → ℕ) :
    HasLatticeLength (∀ i : Fin t, Submodule F (Fin (w i) → F)) (∑ i : Fin t, w i) :=
  hasLatticeLength_pi fun i ↦ hasLatticeLength_submodule_fin_fun F (w i)

/-- On `∀ i : Fin t, Submodule F (Fin (w i) → F)`, `latticeRk` equals the sum of block
`F`-dimensions. -/
theorem latticeRk_sumRank {F : Type*} [DivisionRing F] {t : ℕ} {w : Fin t → ℕ}
    (U : ∀ i : Fin t, Submodule F (Fin (w i) → F)) :
    latticeRk U = ∑ i : Fin t, Module.finrank F (U i) := by
  rw [latticeRk_pi (fun i ↦ hasLatticeLength_submodule_fin_fun F (w i))]
  simp

/-- Sum-rank word support `σ(θ) = (rsupp(θ_1), ..., rsupp(θ_t))` of a multi-block word
`θ : ∀ i : Fin t, Fin (w i) → E`. -/
noncomputable def sumRankWordSupport (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ} (θ : ∀ i : Fin t, Fin (w i) → E) :
    ∀ i : Fin t, Submodule F (Fin (w i) → F) :=
  piSupport (fun i ↦ _root_.RankMetric.rowSupport F E (ι := Fin (w i))) θ

/-- Definitional expansion of `sumRankWordSupport`. -/
theorem sumRankWordSupport_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ} (θ : ∀ i : Fin t, Fin (w i) → E) :
    sumRankWordSupport F θ =
      piSupport (fun i ↦ _root_.RankMetric.rowSupport F E (ι := Fin (w i))) θ := by
  rfl

/-- Block evaluation of `sumRankWordSupport`. -/
@[simp, grind =]
theorem sumRankWordSupport_apply (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ} (θ : ∀ i : Fin t, Fin (w i) → E) (i : Fin t) :
    sumRankWordSupport F θ i = _root_.RankMetric.rowSupport F E (θ i) := by
  rfl

/-- `sumRankWordSupport F` is an `E`-sublinear support map. -/
theorem isSublinearSupport_sumRankWordSupport (F E : Type*) [Field F] [Field E] [Algebra F E]
    {t : ℕ} (w : Fin t → ℕ) :
    IsSublinearSupport E (sumRankWordSupport F (E := E) (t := t) (w := w)) := by
  exact isSublinearSupport_piSupport fun i ↦ isSublinearSupport_rowSupport F E (w i)

/-- For a finite-dimensional extension `E / F`, the sum-rank support submodule `μ(U)` equals the
product `∏_i ⟨U_i⟩_E` of block `E`-spans. -/
theorem supportSubmodule_sumRankWordSupport_eq_pi {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {t : ℕ} {w : Fin t → ℕ}
    (U : ∀ i : Fin t, Submodule F (Fin (w i) → F)) :
    supportSubmodule E (sumRankWordSupport F) (isSublinearSupport_sumRankWordSupport F E w) U =
      Submodule.pi Set.univ fun i ↦
        Submodule.span E (RankMetric.embedWord F E (w i) '' (U i : Set (Fin (w i) → F))) := by
  let hξ : ∀ i : Fin t, IsSublinearSupport E (_root_.RankMetric.rowSupport F E (ι := Fin (w i))) :=
    fun i ↦ isSublinearSupport_rowSupport F E (w i)
  change supportSubmodule E (piSupport _) (isSublinearSupport_piSupport hξ) U = _
  rw [supportSubmodule_piSupport_eq_pi hξ]
  congr 1
  funext i
  exact supportSubmodule_rowSupport_eq_span (F := F) (E := E) (U i)

/-- For a finite-dimensional extension `E / F`, the `E`-dimension of the sum-rank support
submodule `μ(U)` equals `latticeRk U`. -/
theorem finrank_supportSubmodule_sumRankWordSupport {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {t : ℕ} {w : Fin t → ℕ}
    (U : ∀ i : Fin t, Submodule F (Fin (w i) → F)) :
    Module.finrank E
        (supportSubmodule E (sumRankWordSupport F)
          (isSublinearSupport_sumRankWordSupport F E w) U) =
      latticeRk U := by
  exact finrank_supportSubmodule_piSupport
    (fun i ↦ hasLatticeLength_submodule_fin_fun F (w i))
    (fun i ↦ isSublinearSupport_rowSupport F E (w i))
    (fun _ ↦ finrank_supportSubmodule_rowSupport) U

/-- Block evaluation of `setSupport` under `sumRankWordSupport F` equals `RankMetric.rankSupport F`
of the `i`-th block projection. -/
theorem setSupport_sumRankWordSupport_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ} (B : Set (∀ i : Fin t, Fin (w i) → E)) (i : Fin t) :
    setSupport (hasLatticeLength_sumRank F w) (sumRankWordSupport F) B i =
      RankMetric.rankSupport F ((fun θ : ∀ j : Fin t, Fin (w j) → E ↦ θ i) '' B) := by
  let hQ : ∀ j : Fin t, HasLatticeLength (Submodule F (Fin (w j) → F)) (w j) :=
    fun j ↦ hasLatticeLength_submodule_fin_fun F (w j)
  change setSupport (hasLatticeLength_pi hQ)
    (piSupport fun j ↦ _root_.RankMetric.rowSupport F E (ι := Fin (w j))) B i = _
  rw [setSupport_piSupport_apply (hQ := hQ), setSupport_rowSupport_eq_rankSupport]

/-- An `E`-subcode `D ≤ C` in `∀ i : Fin t, Fin (w i) → E` is sum-rank minimal in `C` if it is
`σ`-minimal with respect to `sumRankWordSupport F`. -/
def IsSumRankMinimalIn (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ}
    (D C : Submodule E (∀ i : Fin t, Fin (w i) → E)) : Prop :=
  IsSigmaMinimalSubcode (hasLatticeLength_sumRank F w) (sumRankWordSupport F) C D

/-- Definitional expansion of `IsSumRankMinimalIn`. -/
theorem isSumRankMinimalIn_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ}
    (D C : Submodule E (∀ i : Fin t, Fin (w i) → E)) :
    IsSumRankMinimalIn F D C =
      IsSigmaMinimalSubcode (hasLatticeLength_sumRank F w) (sumRankWordSupport F) C D := by
  rfl

/-- Unfolding characterization of `IsSumRankMinimalIn`. -/
@[simp, grind =]
theorem isSumRankMinimalIn_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ}
    {D C : Submodule E (∀ i : Fin t, Fin (w i) → E)} :
    IsSumRankMinimalIn F D C ↔
      IsSigmaMinimalSubcode (hasLatticeLength_sumRank F w) (sumRankWordSupport F) C D := by
  rfl

/-- A sum-rank code `C ≤ ∀ i : Fin t, Fin (w i) → E` is `r`-minimal with respect to sum-rank metric
if it is `(σ, r)`-minimal under `sumRankWordSupport F`. -/
def IsSumRankMinimalCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ}
    (C : Submodule E (∀ i : Fin t, Fin (w i) → E)) (r : ℕ) : Prop :=
  IsSigmaMinimalCode (hasLatticeLength_sumRank F w) (sumRankWordSupport F) C r

/-- Definitional expansion of `IsSumRankMinimalCode`. -/
theorem isSumRankMinimalCode_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ}
    (C : Submodule E (∀ i : Fin t, Fin (w i) → E)) (r : ℕ) :
    IsSumRankMinimalCode F C r =
      IsSigmaMinimalCode (hasLatticeLength_sumRank F w) (sumRankWordSupport F) C r := by
  rfl

/-- Unfolding characterization of `IsSumRankMinimalCode`. -/
@[simp, grind =]
theorem isSumRankMinimalCode_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {w : Fin t → ℕ}
    {C : Submodule E (∀ i : Fin t, Fin (w i) → E)} {r : ℕ} :
    IsSumRankMinimalCode F C r ↔
      IsSigmaMinimalCode (hasLatticeLength_sumRank F w) (sumRankWordSupport F) C r := by
  rfl

/-- Subspace-equality characterization of `r`-minimal sum-rank codes over a finite-dimensional
extension `E / F`. -/
theorem isSumRankMinimalCode_iff_forall_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {t : ℕ} {w : Fin t → ℕ}
    (C : Submodule E (∀ i : Fin t, Fin (w i) → E)) (r : ℕ) :
    IsSumRankMinimalCode F C r ↔
      ∀ D B : Submodule E (∀ i : Fin t, Fin (w i) → E),
        D ≤ C → B ≤ C → Module.finrank E D = r → Module.finrank E B = r →
          (∀ i : Fin t,
            RankMetric.rankSupport F ((fun θ : ∀ j : Fin t, Fin (w j) → E ↦ θ i) '' (D : Set _)) ≤
              RankMetric.rankSupport F
                ((fun θ : ∀ j : Fin t, Fin (w j) → E ↦ θ i) '' (B : Set _))) →
          D = B := by
  rw [isSumRankMinimalCode_iff,
    isSigmaMinimalCode_iff_forall_eq_of_setSupport_le (hasLatticeLength_sumRank F w)
      (isSublinearSupport_sumRankWordSupport F E w) finrank_supportSubmodule_sumRankWordSupport]
  refine forall₄_congr fun D B _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [Pi.le_def, setSupport_sumRankWordSupport_apply]

end SumRankExample

end LatticeSupport

end Papers.arxiv_2408_15592

end
