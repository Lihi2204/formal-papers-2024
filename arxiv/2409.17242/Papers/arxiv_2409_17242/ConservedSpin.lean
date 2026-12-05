module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher L. Baldwin, "Sub-ballistic
   operator growth in spin chains with heavy-tailed random fields", arXiv:2409.17242 (v1),
   https://arxiv.org/abs/2409.17242, DOI: https://doi.org/10.1103/PhysRevB.111.184204. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17242.Hamiltonian

/-!
# Lack of Operator Spreading Past Conserved Spin $j$ Under $\overline{H}_{\mathrm{fix}, j}$

This module formalizes Section III.B (Eqs. (42)–(47)) of Baldwin (`arXiv:2409.17242v1`).
Omitting $\overline{H}_{\mathrm{osc}, j}$ leaves invariant the closed real subspace
`DisorderedSpinChain.conservedLeftSubmodule` of operators supported on `leSites N j` and
diagonal in $\iota_j(P_j^a)$. Hence neither the Euler iteration (Eq. (42)) nor exact
continuous-time evolution under $\overline{H}_{\mathrm{fix}, j}$ spreads an operator from
`ltSites N j` into `geSites N (j + 1)`.

## Main declarations

- `DisorderedSpinChain.siteProj_mul_comm_of_inter_subset_singleton`: rank-1 site-$j$ projector
  commutation on subsets intersecting in at most $\{j\}$.
- `DisorderedSpinChain.conservedLeftSubmodule`: closed spin-$j$-diagonal left submodule.
- `DisorderedSpinChain.liouvillian_fixedHamiltonian_mem_conservedLeft`: invariance of
  `conservedLeftSubmodule` under $\overline{\mathcal{L}}_{\mathrm{fix}, j}(s)$.
- `DisorderedSpinChain.fixedEulerStep`, `DisorderedSpinChain.fixedEulerStep_mem_conservedLeft`,
  `DisorderedSpinChain.projSuperop_fixedEulerStep_eq_zero`,
  `DisorderedSpinChain.norm_projSuperop_superProp_fixedHamiltonian_le_euler`,
  `DisorderedSpinChain.tendsto_fixedEulerStep`: first-order Euler approximation, vanishing
  projection, projection-error bound, and operator-norm convergence $A_{\mathrm{fix}}^m \to
  A_{\mathrm{fix}}(t)$ as $m \to \infty$ ($\Delta t = t / m \to 0$).
- `DisorderedSpinChain.superProp_fixedHamiltonian_mem_conservedLeft`,
  `DisorderedSpinChain.projSuperop_superProp_fixedHamiltonian_eq_zero`,
  `DisorderedSpinChain.projSuperop_superProp_fixedHamiltonian_site_eq_zero`: exact continuous-time
  absence of operator spreading past site $j$.

## Source correspondence

- `main.tex` (`arXiv:2409.17242v1`, Sec. III.B):
  - `\label{eq:first_order_Heisenberg_equation}`: `fixedEulerStep`,
    `fixedEulerStep_mem_conservedLeft`, `projSuperop_fixedEulerStep_eq_zero`.
  - `\label{eq:first_order_exact_projection_relationship}`:
    `norm_projSuperop_superProp_fixedHamiltonian_le_euler`, `tendsto_fixedEulerStep`.
  - `\label{eq:fixed_Hamiltonian_compact_form}`, `\label{eq:fixed_Hamiltonian_full_commutator}`,
    `\label{eq:fixed_operator_basis_expansion}`,
    `\label{eq:fixed_Hamiltonian_term_basis_expansion}`: `conservedLeftSubmodule`,
    `siteProj_mul_comm_of_inter_subset_singleton`,
    `liouvillian_fixedHamiltonian_mem_conservedLeft`,
    `superProp_fixedHamiltonian_mem_conservedLeft`,
    `projSuperop_superProp_fixedHamiltonian_eq_zero`,
    `projSuperop_superProp_fixedHamiltonian_site_eq_zero`.
-/

public section

open scoped BigOperators InnerProductSpace
open PaperLib.QuantumInformation

namespace Papers.arxiv_2409_17242

namespace DisorderedSpinChain

section SiteProjectorCommutation

private def splitSiteEquiv {N d : ℕ} (j : Fin N) :
    (Fin N → Fin d) ≃ Fin d × ({i : Fin N // i ≠ j} → Fin d) where
  toFun x := (x j, fun i ↦ x i.1)
  invFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  left_inv x := by ext i; by_cases hi : i = j <;> simp [hi]
  right_inv p := by ext <;> [simp; exact by rename_i i; simp [i.2]]

private lemma sum_cfg_eq_sum_site {N d : ℕ} (j : Fin N) (m : Fin N → Fin d)
    (f : (Fin N → Fin d) → ℂ) (hf : ∀ w, (∃ i ≠ j, w i ≠ m i) → f w = 0) :
    ∑ w : Fin N → Fin d, f w = ∑ q : Fin d, f (Function.update m j q) := by
  rw [Fintype.sum_equiv (splitSiteEquiv j) _
    (fun p ↦ f ((splitSiteEquiv j).symm p)) (fun _ ↦ by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single (fun i : {i : Fin N // i ≠ j} ↦ m i.1)]
  · have hupd : (splitSiteEquiv j).symm (q, fun i : {i : Fin N // i ≠ j} ↦ m i.1) =
        Function.update m j q := by ext i; by_cases hij : i = j <;> simp [splitSiteEquiv, hij]
    rw [hupd]
  · intro u _ hu; refine hf _ ?_
    by_contra hall; push Not at hall
    exact hu (funext fun i ↦ by simpa [splitSiteEquiv, i.2] using hall i.1 i.2)
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma sum_conj_localEigBasis_mul_self {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (a : Fin d) :
    ∑ q : Fin d, starRingEnd ℂ ((localEigBasis (C.hlocal_sa j) a).ofLp q) *
        (localEigBasis (C.hlocal_sa j) a).ofLp q = 1 := by
  have h1 : ⟪localEigBasis (C.hlocal_sa j) a, localEigBasis (C.hlocal_sa j) a⟫_ℂ = 1 := by
    rw [inner_localEigBasis, ite_eq_left rfl]
  rw [PiLp.inner_apply] at h1; rw [← h1]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [RCLike.inner_apply, mul_comm]

private lemma matrixElem_siteProj {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (a : Fin d) (x z : Fin N → Fin d) :
    ⟪chainKet x, C.siteProj j a (chainKet z)⟫_ℂ =
      if ∀ i ≠ j, x i = z i then
        (localEigBasis (C.hlocal_sa j) a).ofLp (x j) *
          starRingEnd ℂ ((localEigBasis (C.hlocal_sa j) a).ofLp (z j))
      else 0 := by
  rw [siteProj_def, matrixElem_embedSiteOp]
  split_ifs
  · rw [localEigproj_apply, inner_smul_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, map_one, one_mul, one_mul, mul_comm]
  · rfl

private noncomputable def siteProjSandwichCoeff {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (a : Fin d) (M : SpinChainOp N d) (x z : Fin N → Fin d) : ℂ :=
  ∑ q₁ : Fin d, ∑ q₂ : Fin d,
    starRingEnd ℂ ((localEigBasis (C.hlocal_sa j) a).ofLp q₁) *
      ⟪chainKet (Function.update x j q₁), M (chainKet (Function.update z j q₂))⟫_ℂ *
      (localEigBasis (C.hlocal_sa j) a).ofLp q₂

private lemma siteProjSandwichCoeff_eq_zero {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (a : Fin d) {S : Finset (Fin N)} {M : SpinChainOp N d}
    (hM : IsSupportedOn S M) {x z : Fin N → Fin d} (hxz : ¬ ∀ i ∉ S, i ≠ j → x i = z i) :
    C.siteProjSandwichCoeff j a M x z = 0 := by
  push Not at hxz; obtain ⟨i₀, hi₀S, hi₀j, hne⟩ := hxz
  refine Finset.sum_eq_zero fun q₁ _ ↦ Finset.sum_eq_zero fun q₂ _ ↦ ?_
  have hnot : ¬ ∀ i ∉ S, Function.update x j q₁ i = Function.update z j q₂ i := fun hall ↦
    hne (by simpa [hi₀j] using hall i₀ hi₀S)
  rw [((isSupportedOn_iff S M).1 hM).1 _ _ hnot, mul_zero, zero_mul]

private lemma siteProjSandwichCoeff_congr {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (a : Fin d) {S : Finset (Fin N)} {M : SpinChainOp N d}
    (hM : IsSupportedOn S M) {x z x' z' : Fin N → Fin d}
    (hx : ∀ i ∈ S.erase j, x' i = x i) (hz : ∀ i ∈ S.erase j, z' i = z i)
    (hxz : ∀ i ∉ S, i ≠ j → x i = z i) (hx'z' : ∀ i ∉ S, i ≠ j → x' i = z' i) :
    C.siteProjSandwichCoeff j a M x' z' = C.siteProjSandwichCoeff j a M x z := by
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  by_cases hcond : j ∈ S ∨ q₁ = q₂
  · have hS : ∀ (u u' : Fin N → Fin d) (_ : ∀ i ∈ S.erase j, u' i = u i) (q : Fin d)
        (i : Fin N), i ∈ S → Function.update u' j q i = Function.update u j q i := by
      intro u u' h q i hi; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, h i (Finset.mem_erase.2 ⟨hij, hi⟩)]
    have hSc : ∀ (u v : Fin N → Fin d) (_ : ∀ i ∉ S, i ≠ j → u i = v i)
        (i : Fin N), i ∉ S → Function.update u j q₁ i = Function.update v j q₂ i := by
      intro u v h i hi; by_cases hij : i = j
      · subst hij
        rcases hcond with hS | rfl
        · exact (hi hS).elim
        · simp
      · simp [hij, h i hi hij]
    rw [((isSupportedOn_iff S M).1 hM).2 _ _ _ _ (hS x x' hx q₁) (hS z z' hz q₂)
      (hSc x z hxz) (hSc x' z' hx'z')]
  · push Not at hcond
    have h1 : ¬ ∀ i ∉ S, Function.update x j q₁ i = Function.update z j q₂ i := fun hall ↦
      hcond.2 (by simpa using hall j hcond.1)
    have h2 : ¬ ∀ i ∉ S, Function.update x' j q₁ i = Function.update z' j q₂ i := fun hall ↦
      hcond.2 (by simpa using hall j hcond.1)
    rw [((isSupportedOn_iff S M).1 hM).1 _ _ h1, ((isSupportedOn_iff S M).1 hM).1 _ _ h2]

private lemma matrixElem_siteProj_mul_mul_siteProj {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (a : Fin d) (M : SpinChainOp N d) (x z : Fin N → Fin d) :
    ⟪chainKet x, (C.siteProj j a * M * C.siteProj j a) (chainKet z)⟫_ℂ =
      (localEigBasis (C.hlocal_sa j) a).ofLp (x j) *
        starRingEnd ℂ ((localEigBasis (C.hlocal_sa j) a).ofLp (z j)) *
        C.siteProjSandwichCoeff j a M x z := by
  let φ : Fin d → ℂ := fun q ↦ (localEigBasis (C.hlocal_sa j) a).ofLp q
  have hleft : ∀ w₂ : Fin N → Fin d,
      ⟪chainKet x, (C.siteProj j a * M) (chainKet w₂)⟫_ℂ =
        ∑ q₁ : Fin d, φ (x j) * starRingEnd ℂ (φ q₁) *
          ⟪chainKet (Function.update x j q₁), M (chainKet w₂)⟫_ℂ := by
    intro w₂; rw [matrixElem_mul, sum_cfg_eq_sum_site j x]
    · refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [matrixElem_siteProj, ite_eq_left (fun i hi ↦ by simp [hi])]; simp [φ]
    · intro w ⟨i, hij, hi⟩
      rw [matrixElem_siteProj, ite_eq_right (fun hall ↦ hi (hall i hij).symm), zero_mul]
  rw [matrixElem_mul, sum_cfg_eq_sum_site j z]
  · have hcond : ∀ q₂ : Fin d, ∀ i ≠ j, Function.update z j q₂ i = z i := fun q₂ i hi ↦ by
      simp [hi]
    simp_rw [hleft, matrixElem_siteProj, ite_eq_left (hcond _), Function.update_self]
    rw [siteProjSandwichCoeff, Finset.mul_sum]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q₂ _ ↦ by dsimp only [φ]; ring
  · intro w ⟨i, hij, hi⟩
    rw [matrixElem_siteProj, ite_eq_right (fun hall ↦ hi (hall i hij)), mul_zero]

private lemma siteProjSandwich_prod_matrixElem {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (a : Fin d) {S T : Finset (Fin N)} (hST : ∀ i, i ∈ S → i ∈ T → i = j)
    {X Y : SpinChainOp N d} (hX : IsSupportedOn S X) (hY : IsSupportedOn T Y)
    (x z : Fin N → Fin d) :
    ⟪chainKet x, ((C.siteProj j a * X * C.siteProj j a) *
        (C.siteProj j a * Y * C.siteProj j a)) (chainKet z)⟫_ℂ =
      (localEigBasis (C.hlocal_sa j) a).ofLp (x j) *
        starRingEnd ℂ ((localEigBasis (C.hlocal_sa j) a).ofLp (z j)) *
        C.siteProjSandwichCoeff j a X x (spliceCfg (S.erase j) z x) *
        C.siteProjSandwichCoeff j a Y (spliceCfg (S.erase j) z x) z := by
  let φ : Fin d → ℂ := fun q ↦ (localEigBasis (C.hlocal_sa j) a).ofLp q
  set m : Fin N → Fin d := spliceCfg (S.erase j) z x
  rw [matrixElem_mul]
  simp_rw [matrixElem_siteProj_mul_mul_siteProj]
  rw [sum_cfg_eq_sum_site j m]
  · have hstep :
        ∑ q : Fin d,
          (φ (x j) * starRingEnd ℂ (φ ((Function.update m j q) j)) *
              C.siteProjSandwichCoeff j a X x (Function.update m j q)) *
            (φ ((Function.update m j q) j) * starRingEnd ℂ (φ (z j)) *
              C.siteProjSandwichCoeff j a Y (Function.update m j q) z) =
          (φ (x j) * starRingEnd ℂ (φ (z j)) *
              C.siteProjSandwichCoeff j a X x m * C.siteProjSandwichCoeff j a Y m z) *
            ∑ q : Fin d, starRingEnd ℂ (φ q) * φ q := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Function.update_self, siteProjSandwichCoeff, Function.update_idem]
      dsimp only [φ]; ring
    rw [hstep, sum_conj_localEigBasis_mul_self C j a, mul_one]
  · intro w ⟨i₀, hi₀j, hi₀⟩
    by_cases hi₀S : i₀ ∈ S
    · have hi₀T : i₀ ∉ T := fun hT ↦ hi₀j (hST i₀ hi₀S hT)
      have hwm : m i₀ = z i₀ := by simp [m, hi₀j, hi₀S]
      have hnot : ¬ ∀ i ∉ T, i ≠ j → w i = z i := fun hall ↦
        hi₀ (by rw [hwm]; exact hall i₀ hi₀T hi₀j)
      rw [siteProjSandwichCoeff_eq_zero C j a hY hnot, mul_zero, mul_zero]
    · have hxm : m i₀ = x i₀ := by simp [m, hi₀S]
      have hnot : ¬ ∀ i ∉ S, i ≠ j → x i = w i := fun hall ↦
        hi₀ (by rw [hxm]; exact (hall i₀ hi₀S hi₀j).symm)
      rw [siteProjSandwichCoeff_eq_zero C j a hX hnot, mul_zero, zero_mul]

private lemma siteProjSandwichCoeff_splice_eq {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (a : Fin d) {S T : Finset (Fin N)} (hST : ∀ i, i ∈ S → i ∈ T → i = j)
    {X : SpinChainOp N d} (hX : IsSupportedOn S X) (x z : Fin N → Fin d)
    (hout : ∀ i ∉ S ∪ T, i ≠ j → x i = z i) :
    C.siteProjSandwichCoeff j a X (spliceCfg (T.erase j) z x) z =
      C.siteProjSandwichCoeff j a X x (spliceCfg (S.erase j) z x) := by
  refine siteProjSandwichCoeff_congr C j a hX ?_ (fun i hi ↦ by simp [hi])
    (fun i hiS _ ↦ by simp [hiS]) ?_
  · intro i hi; rcases Finset.mem_erase.1 hi with ⟨hij, hiS⟩
    have hiT : i ∉ T := fun hT ↦ hij (hST i hiS hT)
    simp [hiT]
  · intro i hiS hij; by_cases hiT : i ∈ T
    · simp [hij, hiT]
    · exact by simp [hiT, hout i (Finset.mem_union.not.2 (not_or.2 ⟨hiS, hiT⟩)) hij]

/-- Rank-1 site-$j$ projector commutation: if $S \cap T \subseteq \{j\}$ and $X, Y$ are supported
on $S$ and $T$ respectively, then $(\iota_j(P_j^a) X \iota_j(P_j^a))$ and
$(\iota_j(P_j^a) Y \iota_j(P_j^a))$ commute. -/
theorem siteProj_mul_comm_of_inter_subset_singleton {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (a : Fin d) {S T : Finset (Fin N)} (hST : ∀ i, i ∈ S → i ∈ T → i = j)
    {X Y : SpinChainOp N d} (hX : IsSupportedOn S X) (hY : IsSupportedOn T Y) :
    (C.siteProj j a * X * C.siteProj j a) * (C.siteProj j a * Y * C.siteProj j a) =
      (C.siteProj j a * Y * C.siteProj j a) * (C.siteProj j a * X * C.siteProj j a) := by
  apply ext_chainKet; intro x z
  rw [siteProjSandwich_prod_matrixElem C j a hST hX hY x z,
    siteProjSandwich_prod_matrixElem C j a (fun i h1 h2 ↦ hST i h2 h1) hY hX x z]
  by_cases hout : ∀ i ∉ S ∪ T, i ≠ j → x i = z i
  · have hout' : ∀ i ∉ T ∪ S, i ≠ j → x i = z i := fun i hi ↦
      hout i (by simpa [Finset.union_comm] using hi)
    rw [siteProjSandwichCoeff_splice_eq C j a hST hX x z hout,
      ← siteProjSandwichCoeff_splice_eq C j a (fun i h1 h2 ↦ hST i h2 h1) hY x z hout']; ring
  · push Not at hout; obtain ⟨i₀, hi₀, hi₀j, hne⟩ := hout
    have hi₀S : i₀ ∉ S := fun h ↦ hi₀ (Finset.mem_union_left T h)
    have hi₀T : i₀ ∉ T := fun h ↦ hi₀ (Finset.mem_union_right S h)
    have hY0 : C.siteProjSandwichCoeff j a Y (spliceCfg (S.erase j) z x) z = 0 :=
      siteProjSandwichCoeff_eq_zero C j a hY fun hall ↦
        hne (by simpa [hi₀S] using hall i₀ hi₀T hi₀j)
    have hX0 : C.siteProjSandwichCoeff j a X (spliceCfg (T.erase j) z x) z = 0 :=
      siteProjSandwichCoeff_eq_zero C j a hX fun hall ↦
        hne (by simpa [hi₀T] using hall i₀ hi₀S hi₀j)
    rw [hY0, hX0, mul_zero, mul_zero]

end SiteProjectorCommutation

section ConservedLeftSubmodule

/-- Closed real subspace of `SpinChainOp N d` consisting of operators supported on `leSites N j`
that are diagonal in the eigenprojectors $\iota_j(P_j^a)$ of $\hat{s}_j$. -/
noncomputable def conservedLeftSubmodule {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) :
    Submodule ℝ (SpinChainOp N d) where
  carrier := {B | IsSupportedOn (leSites N j) B ∧
    ∑ a : Fin d, C.siteProj j a * B * C.siteProj j a = B}
  zero_mem' := ⟨isSupportedOn_zero _, by simp⟩
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, by
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib, hA.2, hB.2]⟩
  smul_mem' c {B} hB := ⟨hB.1.smul (c : ℂ), by
    have hsmul : c • B = (c : ℂ) • B := rfl
    rw [hsmul]; simp_rw [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, hB.2]⟩

@[simp]
lemma mem_conservedLeftSubmodule {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    {B : SpinChainOp N d} :
    B ∈ C.conservedLeftSubmodule j ↔
      IsSupportedOn (leSites N j) B ∧ ∑ a : Fin d, C.siteProj j a * B * C.siteProj j a = B :=
  Iff.rfl

private lemma continuous_sum_clm {N d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SpinChainOp N d → SpinChainOp N d) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun B ↦ ∑ i ∈ s, f i B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ ?_)
    exact hf i (Finset.mem_insert_of_mem hi)

/-- Topological closedness of `C.conservedLeftSubmodule j`. -/
lemma isClosed_conservedLeftSubmodule {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) :
    IsClosed (C.conservedLeftSubmodule j : Set (SpinChainOp N d)) := by
  have heq : (C.conservedLeftSubmodule j : Set (SpinChainOp N d)) =
      {B : SpinChainOp N d | IsSupportedOn (leSites N j) B} ∩
      {B : SpinChainOp N d | ∑ a : Fin d, C.siteProj j a * B * C.siteProj j a = B} := by
    ext B; simp [mem_conservedLeftSubmodule]
  rw [heq]
  refine (isClosed_isSupportedOn (leSites N j)).inter (isClosed_eq ?_ continuous_id)
  exact continuous_sum_clm Finset.univ _ fun a _ ↦
    (continuous_const.mul continuous_id).mul continuous_const

/-- Any operator supported on `ltSites N j` belongs to `C.conservedLeftSubmodule j`. -/
lemma mem_conservedLeftSubmodule_of_ltSites {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    {A : SpinChainOp N d} (hA : IsSupportedOn (ltSites N j) A) :
    A ∈ C.conservedLeftSubmodule j := by
  refine ⟨hA.mono (ltSites_subset_leSites (j : ℤ)), ?_⟩
  have hdisj : Disjoint ({j} : Finset (Fin N)) (ltSites N j) := by
    rw [Finset.disjoint_singleton_left, mem_ltSites]; exact lt_irrefl _
  have hcomm : ∀ a : Fin d, C.siteProj j a * A = A * C.siteProj j a := fun a ↦
    (C.isSupportedOn_siteProj j a).commute_of_disjoint hdisj hA
  calc ∑ a : Fin d, C.siteProj j a * A * C.siteProj j a
      = ∑ a : Fin d, A * (C.siteProj j a * C.siteProj j a) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hcomm a, mul_assoc]
    _ = ∑ a : Fin d, A * C.siteProj j a := Finset.sum_congr rfl fun a _ ↦ by simp
    _ = A * ∑ a : Fin d, C.siteProj j a := (Finset.mul_sum _ _ _).symm
    _ = A := by rw [C.sum_siteProj j, mul_one]

/-- Every operator in `C.conservedLeftSubmodule j` is annihilated by $\mathcal{P}_{\ge j + 1}$. -/
lemma projSuperop_geSites_eq_zero_of_mem {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    {B : SpinChainOp N d} (hB : B ∈ C.conservedLeftSubmodule j) :
    projSuperop (geSites N ((j : ℤ) + 1)) B = 0 :=
  projSuperop_eq_zero_of_disjoint
    (disjoint_leSites_geSites (lt_add_one (j : ℤ))).symm ((C.mem_conservedLeftSubmodule j).1 hB).1

end ConservedLeftSubmodule

section FixedDynamics

private lemma siteProj_mul_self {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (a : Fin d) :
    C.siteProj j a * C.siteProj j a = C.siteProj j a := by
  simp

private lemma siteProj_mul_mul_self {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (a : Fin d) (X : SpinChainOp N d) :
    C.siteProj j a * (C.siteProj j a * X) = C.siteProj j a * X := by
  rw [← mul_assoc, C.siteProj_mul_self j a]

private lemma siteProj_mul_mul_of_ne {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    {a c : Fin d} (h : a ≠ c) (X : SpinChainOp N d) :
    C.siteProj j a * (C.siteProj j c * X) = 0 := by
  rw [← mul_assoc, C.siteProj_mul j a c, ite_eq_right h, zero_mul]

private lemma sum_siteProj_conj_sum_siteProj {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (Z : Fin d → SpinChainOp N d) :
    ∑ c : Fin d, C.siteProj j c * (∑ a : Fin d, C.siteProj j a * Z a * C.siteProj j a) *
        C.siteProj j c =
      ∑ a : Fin d, C.siteProj j a * Z a * C.siteProj j a := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · simp only [mul_assoc, C.siteProj_mul_mul_self, C.siteProj_mul_self]
  · intro a _ hac; simp only [mul_assoc, C.siteProj_mul_mul_of_ne j hac.symm, zero_mul]

private lemma sum_siteProj_sandwiched_comm {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (D B : SpinChainOp N d)
    (hBdiag : ∑ a : Fin d, C.siteProj j a * B * C.siteProj j a = B) :
    (∑ a : Fin d, C.siteProj j a * D * C.siteProj j a) * B -
        B * ∑ a : Fin d, C.siteProj j a * D * C.siteProj j a =
      ∑ a : Fin d, C.siteProj j a *
        ((C.siteProj j a * D * C.siteProj j a) * B - B * (C.siteProj j a * D * C.siteProj j a)) *
        C.siteProj j a := by
  let K : Fin d → SpinChainOp N d := fun a ↦ C.siteProj j a * D * C.siteProj j a
  have h1 :
      (∑ a : Fin d, K a) * B = ∑ a : Fin d, C.siteProj j a * (K a * B) * C.siteProj j a := by
    conv_lhs => rw [← hBdiag]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp only [K, mul_assoc, C.siteProj_mul_mul_self]
    · intro c _ hca; simp only [K, mul_assoc, C.siteProj_mul_mul_of_ne j hca.symm, mul_zero]
  have h2 : B * ∑ a : Fin d, K a = ∑ a : Fin d, C.siteProj j a * (B * K a) * C.siteProj j a := by
    conv_lhs => rw [← hBdiag]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp only [K, mul_assoc, C.siteProj_mul_mul_self, C.siteProj_mul_self]
    · intro c _ hca; simp only [K, mul_assoc, C.siteProj_mul_mul_of_ne j hca, mul_zero]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_sub, sub_mul]

/-- Invariance of `C.conservedLeftSubmodule j` under the fixed-spin Liouvillian
$\overline{\mathcal{L}}_{\mathrm{fix}, j}(s)$. -/
theorem liouvillian_fixedHamiltonian_mem_conservedLeft {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) {B : SpinChainOp N d}
    (hB : B ∈ C.conservedLeftSubmodule j) :
    liouvillian (C.fixedHamiltonian j hj0 hjN) s B ∈ C.conservedLeftSubmodule j := by
  obtain ⟨hBsupp, hBdiag⟩ := (C.mem_conservedLeftSubmodule j).1 hB
  let H_L := C.leftOuterHamiltonian j s
  let H_R := C.rightOuterHamiltonian j s
  let L : Fin d → SpinChainOp N d := fun a ↦ C.leftBlockDiag j hj0 a s
  let R : Fin d → SpinChainOp N d := fun a ↦ C.rightBlockDiag j hjN a s
  have hcomm_R : H_R * B = B * H_R :=
    (C.isSupportedOn_rightOuterHamiltonian j s).commute_of_disjoint
      (disjoint_leSites_geSites (lt_add_one (j : ℤ))).symm hBsupp
  have hcomm_RB : (∑ a : Fin d, R a) * B = B * ∑ a : Fin d, R a := by
    have hST : ∀ i : Fin N,
        i ∈ ({j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N)) → i ∈ leSites N j → i = j := by
      intro i hiS hiT; simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
      rw [mem_leSites] at hiT; rcases hiS with rfl | rfl
      · rfl
      · dsimp only at hiT; omega
    refine sub_eq_zero.1 ?_
    calc (∑ a : Fin d, R a) * B - B * ∑ a : Fin d, R a
        = ∑ a : Fin d, C.siteProj j a * (R a * B - B * R a) * C.siteProj j a := by
            simpa only [R, rightBlockDiag_def] using
              sum_siteProj_sandwiched_comm C j (C.rightDressedBond j hjN s) B hBdiag
      _ = 0 := Finset.sum_eq_zero fun a _ ↦ ?_
    have hcomm_a := C.siteProj_mul_comm_of_inter_subset_singleton j a hST
      (C.isSupportedOn_rightDressedBond j hjN s) hBsupp
    rw [mul_sub, sub_mul, sub_eq_zero]
    simpa only [R, rightBlockDiag_def, mul_assoc, C.siteProj_mul_mul_self,
      C.siteProj_mul_self] using hcomm_a
  have hHfix : C.fixedHamiltonian j hj0 hjN s * B - B * C.fixedHamiltonian j hj0 hjN s =
      (H_L * B - B * H_L) + ((∑ a : Fin d, L a) * B - B * ∑ a : Fin d, L a) := by
    rw [C.fixedHamiltonian_eq_split j hj0 hjN s]; simp_rw [Finset.sum_add_distrib]
    change (H_L + H_R + (∑ a : Fin d, L a + ∑ a : Fin d, R a)) * B -
        B * (H_L + H_R + (∑ a : Fin d, L a + ∑ a : Fin d, R a)) = _
    simp only [add_mul, mul_add]; rw [hcomm_R, hcomm_RB]; abel
  have hHL_le : IsSupportedOn (leSites N j) H_L :=
    (C.isSupportedOn_leftOuterHamiltonian j s).mono (ltSites_subset_leSites (j : ℤ))
  have hL_le : ∀ a : Fin d, IsSupportedOn (leSites N j) (L a) := by
    intro a; refine (C.isSupportedOn_leftBlockDiag j hj0 a s).mono fun i hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rw [mem_leSites]
    rcases hi with rfl | rfl <;> [dsimp only; skip] <;> omega
  have hrem_le : IsSupportedOn (leSites N j) (H_L + ∑ a : Fin d, L a) :=
    hHL_le.add (IsSupportedOn.finset_sum _ _ fun a _ ↦ hL_le a)
  have hsupp : IsSupportedOn (leSites N j) (liouvillian (C.fixedHamiltonian j hj0 hjN) s B) := by
    rw [liouvillian_apply, hHfix, show (H_L * B - B * H_L) + ((∑ a : Fin d, L a) * B -
        B * ∑ a : Fin d, L a) = (H_L + ∑ a : Fin d, L a) * B - B * (H_L + ∑ a : Fin d, L a) by
      simp only [add_mul, mul_add]; abel]
    exact ((hrem_le.mul hBsupp).sub (hBsupp.mul hrem_le)).smul Complex.I
  have hdisj_HL : Disjoint (ltSites N j) ({j} : Finset (Fin N)) := by
    rw [Finset.disjoint_singleton_right, mem_ltSites]; exact lt_irrefl _
  have hcomm_HL : ∀ a : Fin d, H_L * C.siteProj j a = C.siteProj j a * H_L := fun a ↦
    (C.isSupportedOn_leftOuterHamiltonian j s).commute_of_disjoint hdisj_HL
      (C.isSupportedOn_siteProj j a)
  have hHL_expand : H_L * B - B * H_L =
      ∑ a : Fin d, C.siteProj j a * (H_L * B - B * H_L) * C.siteProj j a := by
    conv_lhs => rw [← hBdiag]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hl : H_L * (C.siteProj j a * B * C.siteProj j a) =
        C.siteProj j a * (H_L * B) * C.siteProj j a := by
      simp only [mul_assoc]; rw [← mul_assoc H_L, hcomm_HL a, mul_assoc]
    have hr : (C.siteProj j a * B * C.siteProj j a) * H_L =
        C.siteProj j a * (B * H_L) * C.siteProj j a := by
      simp only [mul_assoc]; rw [← hcomm_HL a]
    rw [hl, hr, mul_sub, sub_mul]
  have hL_expand : (∑ a : Fin d, L a) * B - B * ∑ a : Fin d, L a =
      ∑ a : Fin d, C.siteProj j a * (L a * B - B * L a) * C.siteProj j a := by
    simpa only [L, leftBlockDiag_def] using
      sum_siteProj_sandwiched_comm C j (C.leftDressedBond j hj0 s) B hBdiag
  let Z : Fin d → SpinChainOp N d := fun a ↦ (H_L * B - B * H_L) + (L a * B - B * L a)
  have hdiag :
      ∑ c : Fin d, C.siteProj j c * liouvillian (C.fixedHamiltonian j hj0 hjN) s B *
          C.siteProj j c = liouvillian (C.fixedHamiltonian j hj0 hjN) s B := by
    have hcomm_Z : liouvillian (C.fixedHamiltonian j hj0 hjN) s B =
        Complex.I • ∑ a : Fin d, C.siteProj j a * Z a * C.siteProj j a := by
      rw [liouvillian_apply, hHfix, hHL_expand, hL_expand, ← Finset.sum_add_distrib]
      exact congrArg (Complex.I • ·)
        (Finset.sum_congr rfl fun a _ ↦ by simp only [Z, mul_add, add_mul])
    rw [hcomm_Z]
    simp_rw [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, sum_siteProj_conj_sum_siteProj]
  exact (C.mem_conservedLeftSubmodule j).2 ⟨hsupp, hdiag⟩

end FixedDynamics

section EulerAndExactNoSpreading

/-- First-order Euler approximation $A_{\mathrm{fix}}^m$ to evolution under
$\overline{H}_{\mathrm{fix}, j}$ with time step $\Delta t$. -/
noncomputable def fixedEulerStep {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (dt : ℝ) (A₀ : SpinChainOp N d) :
    ℕ → SpinChainOp N d
  | 0 => A₀
  | m + 1 =>
    let cur := C.fixedEulerStep j hj0 hjN dt A₀ m
    cur + (dt : ℂ) • liouvillian (C.fixedHamiltonian j hj0 hjN) ((m : ℝ) * dt) cur

@[simp]
lemma fixedEulerStep_zero {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (dt : ℝ) (A₀ : SpinChainOp N d) :
    C.fixedEulerStep j hj0 hjN dt A₀ 0 = A₀ := by rfl

@[simp]
lemma fixedEulerStep_succ {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (dt : ℝ) (A₀ : SpinChainOp N d) (m : ℕ) :
    C.fixedEulerStep j hj0 hjN dt A₀ (m + 1) =
      C.fixedEulerStep j hj0 hjN dt A₀ m +
        (dt : ℂ) • liouvillian (C.fixedHamiltonian j hj0 hjN) ((m : ℝ) * dt)
          (C.fixedEulerStep j hj0 hjN dt A₀ m) := by rfl

/-- Every iterate `C.fixedEulerStep j hj0 hjN dt A₀ m` stays in `C.conservedLeftSubmodule j`. -/
theorem fixedEulerStep_mem_conservedLeft {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (dt : ℝ) {A₀ : SpinChainOp N d}
    (hA₀ : A₀ ∈ C.conservedLeftSubmodule j) (m : ℕ) :
    C.fixedEulerStep j hj0 hjN dt A₀ m ∈ C.conservedLeftSubmodule j := by
  induction m with
  | zero => simpa using hA₀
  | succ m ih =>
    rw [fixedEulerStep_succ]
    refine (C.conservedLeftSubmodule j).add_mem ih ?_
    exact (C.conservedLeftSubmodule j).smul_mem dt
      (C.liouvillian_fixedHamiltonian_mem_conservedLeft j hj0 hjN ((m : ℝ) * dt) ih)

/-- Vanishing projection $\mathcal{P}_{\ge j + 1} A_{\mathrm{fix}}^m = 0$ for every Euler step
when $A_0$ is supported on `ltSites N j`. -/
theorem projSuperop_fixedEulerStep_eq_zero {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (dt : ℝ) {A₀ : SpinChainOp N d}
    (hA₀ : IsSupportedOn (ltSites N j) A₀) (m : ℕ) :
    projSuperop (geSites N ((j : ℤ) + 1)) (C.fixedEulerStep j hj0 hjN dt A₀ m) = 0 :=
  C.projSuperop_geSites_eq_zero_of_mem j
    (C.fixedEulerStep_mem_conservedLeft j hj0 hjN dt
      (C.mem_conservedLeftSubmodule_of_ltSites j hA₀) m)

/-- Projection bound comparing exact continuous-time evolution under
$\overline{H}_{\mathrm{fix}, j}$ against any first-order Euler iterate $A_{\mathrm{fix}}^m$:
$\lVert \mathcal{P}_{\ge j + 1} A_{\mathrm{fix}}(t) \rVert \le
\lVert \mathcal{P}_{\ge j + 1}(A_{\mathrm{fix}}(t) - A_{\mathrm{fix}}^m) \rVert +
\lVert \mathcal{P}_{\ge j + 1} A_{\mathrm{fix}}^m \rVert \le
2 \lVert A_{\mathrm{fix}}(t) - A_{\mathrm{fix}}^m \rVert$. -/
theorem norm_projSuperop_superProp_fixedHamiltonian_le_euler {N d : ℕ}
    (C : DisorderedSpinChain N d) (j : Fin N) (hj0 : 0 < j.1) (hjN : j.1 + 1 < N)
    (t s dt : ℝ) {A₀ : SpinChainOp N d} (hA₀ : IsSupportedOn (ltSites N j) A₀) (m : ℕ) :
    ‖projSuperop (geSites N ((j : ℤ) + 1))
        (superProp (C.fixedHamiltonian j hj0 hjN) t s A₀)‖ ≤
      ‖projSuperop (geSites N ((j : ℤ) + 1))
        (superProp (C.fixedHamiltonian j hj0 hjN) t s A₀ -
          C.fixedEulerStep j hj0 hjN dt A₀ m)‖ +
      ‖projSuperop (geSites N ((j : ℤ) + 1)) (C.fixedEulerStep j hj0 hjN dt A₀ m)‖ ∧
    ‖projSuperop (geSites N ((j : ℤ) + 1))
        (superProp (C.fixedHamiltonian j hj0 hjN) t s A₀ -
          C.fixedEulerStep j hj0 hjN dt A₀ m)‖ +
      ‖projSuperop (geSites N ((j : ℤ) + 1)) (C.fixedEulerStep j hj0 hjN dt A₀ m)‖ ≤
      2 * ‖superProp (C.fixedHamiltonian j hj0 hjN) t s A₀ -
        C.fixedEulerStep j hj0 hjN dt A₀ m‖ := by
  let ω := geSites N ((j : ℤ) + 1)
  let A_t := superProp (C.fixedHamiltonian j hj0 hjN) t s A₀
  let A_m := C.fixedEulerStep j hj0 hjN dt A₀ m
  refine ⟨?_, ?_⟩
  · have hsplit : projSuperop ω A_t = projSuperop ω (A_t - A_m) + projSuperop ω A_m := by
      rw [← projSuperop_add, sub_add_cancel]
    rw [hsplit]
    exact norm_add_le _ _
  · have hzero : projSuperop ω A_m = 0 :=
      C.projSuperop_fixedEulerStep_eq_zero j hj0 hjN dt hA₀ m
    rw [hzero, norm_zero, add_zero]
    exact norm_projSuperop_le ω (A_t - A_m)

private lemma fixedEulerStep_zero_dt {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (A₀ : SpinChainOp N d) (m : ℕ) :
    C.fixedEulerStep j hj0 hjN 0 A₀ m = A₀ := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

/-- As the step count $m \to \infty$ (with $\Delta t = t / m \to 0$), the first-order Euler
iterate `C.fixedEulerStep j hj0 hjN (t / m) A₀ m` converges in operator norm to exact evolution
`superProp (C.fixedHamiltonian j hj0 hjN) t 0 A₀` (Sec. III.B, below Eq. (42b)). -/
theorem tendsto_fixedEulerStep {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (t : ℝ) (A₀ : SpinChainOp N d) :
    Filter.Tendsto
      (fun m : ℕ ↦ C.fixedEulerStep j hj0 hjN (t / (m : ℝ)) A₀ m)
      Filter.atTop
      (nhds (superProp (C.fixedHamiltonian j hj0 hjN) t 0 A₀)) := by
  let H₀ := C.fixedHamiltonian j hj0 hjN
  have hH₀ : Continuous H₀ := C.continuous_fixedHamiltonian j hj0 hjN
  have hsa : ∀ s, (H₀ s).adjoint = H₀ s := C.adjoint_fixedHamiltonian j hj0 hjN
  by_cases ht0 : t = 0
  · subst ht0
    have hself : superProp H₀ 0 0 A₀ = A₀ := superProp_self hH₀ hsa 0 A₀
    rw [hself]
    simp_rw [zero_div, C.fixedEulerStep_zero_dt j hj0 hjN A₀]
    exact tendsto_const_nhds
  · let y : ℝ → SpinChainOp N d := fun s ↦ superProp H₀ s 0 A₀
    let F : ℝ → SpinChainOp N d := fun s ↦ liouvillian H₀ s (y s)
    have hy_deriv : ∀ s, HasDerivAt y (F s) s := fun s ↦ hasDerivAt_superProp_left hH₀ hsa s 0 A₀
    have hy_cont : Continuous y := continuous_superProp_left hH₀ 0 A₀
    have hF_cont : Continuous F := by
      change Continuous fun s ↦ Complex.I • (H₀ s * y s - y s * H₀ s)
      exact continuous_const_smul_op Complex.I
        (continuous_sub_op (continuous_mul_op hH₀ hy_cont) (continuous_mul_op hy_cont hH₀))
    let I : Set ℝ := Set.uIcc 0 t
    obtain ⟨B₀, hB₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn hH₀.continuousOn
    let M : ℝ := 2 * max B₀ 0
    have hM_nn : 0 ≤ M := by positivity
    have hL_bound : ∀ s ∈ I, ∀ X : SpinChainOp N d, ‖liouvillian H₀ s X‖ ≤ M * ‖X‖ := by
      intro s hs X
      have hBs : ‖H₀ s‖ ≤ max B₀ 0 := (hB₀ s hs).trans (le_max_left B₀ 0)
      exact (norm_liouvillian_apply_le H₀ s X).trans
        (by dsimp only [M]; gcongr)
    have huc := Metric.uniformContinuousOn_iff.mp
      ((isCompact_uIcc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous
        hF_cont.continuousOn)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (2 * (Real.exp (|t| * M) * |t| + 1))
    have hη : 0 < η := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|t| / δ)
    refine ⟨max N₀ 1, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := (le_max_right N₀ 1).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let dt : ℝ := t / (m : ℝ)
    have hdt_abs : |dt| = |t| / (m : ℝ) := by
      dsimp only [dt]
      rw [abs_div, abs_of_pos hm_pos]
    have hdt_lt_δ : |dt| < δ := by
      rw [hdt_abs, div_lt_iff₀ hm_pos]
      have hN₀_le : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left N₀ 1).trans hm
      have h1 : |t| < δ * (N₀ : ℝ) := (div_lt_iff₀' hδ_pos).mp hN₀
      nlinarith
    have hgrid_mem : ∀ k ≤ m, (k : ℝ) * dt ∈ I := by
      intro k hk
      have hk0 : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
      have hk1 : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hk)
      have heq : (k : ℝ) * dt = ((k : ℝ) / (m : ℝ)) * t := by dsimp only [dt]; ring
      rw [heq]
      dsimp only [I]
      rcases le_total 0 t with ht_nn | ht_np
      · rw [Set.uIcc_of_le ht_nn]
        exact ⟨mul_nonneg hk0 ht_nn, mul_le_of_le_one_left ht_nn hk1⟩
      · rw [Set.uIcc_of_ge ht_np]
        exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hk0 ht_np⟩
    have herr_step : ∀ k ≤ m,
        ‖y ((k : ℝ) * dt) - C.fixedEulerStep j hj0 hjN dt A₀ k‖ ≤
          (1 + |dt| * M) ^ k * (k : ℝ) * |dt| * η := by
      intro k hk
      induction k with
      | zero =>
        have hy0 : y 0 = A₀ := superProp_self hH₀ hsa 0 A₀
        simp [hy0]
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        have ih_k := ih hk_lt.le
        let a : ℝ := (k : ℝ) * dt
        let b : ℝ := ((k + 1 : ℕ) : ℝ) * dt
        have hba : b - a = dt := by dsimp only [a, b]; push_cast; ring
        have hy_diff : y b - y a = ∫ u in a..b, F u :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u _ ↦ hy_deriv u) (hF_cont.intervalIntegrable a b)).symm
        have hconst_int : ∫ _u in a..b, F a = (dt : ℂ) • F a := by
          rw [intervalIntegral.integral_const, hba]
          ext ψ
          simp [Complex.real_smul]
        let e_k : SpinChainOp N d := y a - C.fixedEulerStep j hj0 hjN dt A₀ k
        have he_succ :
            y b - C.fixedEulerStep j hj0 hjN dt A₀ (k + 1) =
              (e_k + (dt : ℂ) • liouvillian H₀ a e_k) + ∫ u in a..b, (F u - F a) := by
          have hsub_int : (∫ u in a..b, (F u - F a)) = (∫ u in a..b, F u) - ∫ _u in a..b, F a :=
            intervalIntegral.integral_sub (hF_cont.intervalIntegrable a b) intervalIntegrable_const
          have hL_lin : liouvillian H₀ a e_k =
              F a - liouvillian H₀ a (C.fixedEulerStep j hj0 hjN dt A₀ k) := by
            dsimp only [e_k, F]
            simp only [liouvillian_apply, mul_sub, sub_mul, smul_sub]
            abel
          rw [hsub_int, ← hy_diff, hconst_int, fixedEulerStep_succ]
          change y b - (C.fixedEulerStep j hj0 hjN dt A₀ k +
              (dt : ℂ) • liouvillian H₀ a (C.fixedEulerStep j hj0 hjN dt A₀ k)) = _
          rw [hL_lin, smul_sub]
          dsimp only [e_k]
          abel
        have hint_le : ‖∫ u in a..b, (F u - F a)‖ ≤ η * |dt| := by
          have hsub_I : Set.uIcc a b ⊆ I :=
            Set.uIcc_subset_uIcc (hgrid_mem k hk_lt.le) (hgrid_mem (k + 1) hk)
          have hbound_u : ∀ u ∈ Set.uIoc a b, ‖F u - F a‖ ≤ η := by
            intro u hu
            have huIcc : u ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hu
            have hdist : dist u a < δ := by
              have hle : |u - a| ≤ |b - a| := by
                rcases le_total a b with hab | hba'
                · rw [Set.uIcc_of_le hab] at huIcc
                  rw [abs_of_nonneg (sub_nonneg.mpr huIcc.1), abs_of_nonneg (sub_nonneg.mpr hab)]
                  linarith [huIcc.2]
                · rw [Set.uIcc_of_ge hba'] at huIcc
                  rw [abs_of_nonpos (sub_nonpos.mpr huIcc.2), abs_of_nonpos (sub_nonpos.mpr hba')]
                  linarith [huIcc.1]
              rw [Real.dist_eq, hba] at *
              exact hle.trans_lt hdt_lt_δ
            exact (dist_eq_norm (F u) (F a) ▸
              (hδ u (hsub_I huIcc) a (hgrid_mem k hk_lt.le) hdist).le)
          simpa only [hba] using intervalIntegral.norm_integral_le_of_norm_le_const hbound_u
        have hlin_le : ‖e_k + (dt : ℂ) • liouvillian H₀ a e_k‖ ≤ (1 + |dt| * M) * ‖e_k‖ := by
          calc ‖e_k + (dt : ℂ) • liouvillian H₀ a e_k‖
              ≤ ‖e_k‖ + ‖(dt : ℂ) • liouvillian H₀ a e_k‖ := norm_add_le _ _
            _ = ‖e_k‖ + |dt| * ‖liouvillian H₀ a e_k‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖e_k‖ + |dt| * (M * ‖e_k‖) :=
                add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left (hL_bound a (hgrid_mem k hk_lt.le) e_k) (abs_nonneg _))
            _ = (1 + |dt| * M) * ‖e_k‖ := by ring
        have hpow_ge1 : 1 ≤ (1 + |dt| * M) ^ (k + 1) :=
          one_le_pow₀ (le_add_of_nonneg_right (by positivity))
        rw [he_succ]
        calc ‖(e_k + (dt : ℂ) • liouvillian H₀ a e_k) + ∫ u in a..b, (F u - F a)‖
            ≤ ‖e_k + (dt : ℂ) • liouvillian H₀ a e_k‖ + ‖∫ u in a..b, (F u - F a)‖ :=
              norm_add_le _ _
          _ ≤ (1 + |dt| * M) * ‖e_k‖ + η * |dt| := add_le_add hlin_le hint_le
          _ ≤ (1 + |dt| * M) * ((1 + |dt| * M) ^ k * (k : ℝ) * |dt| * η) +
                (1 + |dt| * M) ^ (k + 1) * |dt| * η := by
              refine add_le_add (mul_le_mul_of_nonneg_left ih_k (by positivity)) ?_
              nlinarith [mul_nonneg (abs_nonneg dt) hη.le]
          _ = (1 + |dt| * M) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) * |dt| * η := by
              push_cast
              ring
    have hm_dt : (m : ℝ) * dt = t := mul_div_cancel₀ t hm_pos.ne'
    have hm_abs_dt : (m : ℝ) * |dt| = |t| := by
      rw [hdt_abs, mul_div_cancel₀ |t| hm_pos.ne']
    have hpow_exp : (1 + |dt| * M) ^ m ≤ Real.exp (|t| * M) := by
      calc (1 + |dt| * M) ^ m
          ≤ (Real.exp (|dt| * M)) ^ m :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (|dt| * M)]) m
        _ = Real.exp ((m : ℝ) * (|dt| * M)) := (Real.exp_nat_mul (|dt| * M) m).symm
        _ = Real.exp (|t| * M) := by rw [← mul_assoc, hm_abs_dt]
    have hfin := herr_step m le_rfl
    rw [hm_dt] at hfin
    rw [dist_comm, dist_eq_norm]
    have hprod_le :
        (1 + |dt| * M) ^ m * (m : ℝ) * |dt| * η ≤ Real.exp (|t| * M) * |t| * η := by
      rw [mul_assoc ((1 + |dt| * M) ^ m) (m : ℝ) |dt|, hm_abs_dt]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow_exp (abs_nonneg t)) hη.le
    have hstrict : Real.exp (|t| * M) * |t| * η < ε := by
      dsimp only [η]
      have hden : 0 < 2 * (Real.exp (|t| * M) * |t| + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      have hexp_nn : 0 ≤ Real.exp (|t| * M) * |t| := by positivity
      nlinarith
    exact (hfin.trans hprod_le).trans_lt hstrict

/-- Continuous-time invariance of `C.conservedLeftSubmodule j` under
`superProp (C.fixedHamiltonian j hj0 hjN) t s`. -/
theorem superProp_fixedHamiltonian_mem_conservedLeft {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (t s : ℝ) {B : SpinChainOp N d}
    (hB : B ∈ C.conservedLeftSubmodule j) :
    superProp (C.fixedHamiltonian j hj0 hjN) t s B ∈ C.conservedLeftSubmodule j :=
  superProp_mem_of_closed_invariant (C.conservedLeftSubmodule j)
    (C.isClosed_conservedLeftSubmodule j) (C.continuous_fixedHamiltonian j hj0 hjN)
    (C.adjoint_fixedHamiltonian j hj0 hjN)
    (fun r _ hX ↦ C.liouvillian_fixedHamiltonian_mem_conservedLeft j hj0 hjN r hX) t s hB

/-- Lack of operator spreading past conserved spin $j$: if $A_0$ is supported on `ltSites N j`,
then $\mathcal{P}_{\ge j + 1}(\overline{\mathcal{U}}_{\mathrm{fix}, j}(t, s)(A_0)) = 0$. -/
theorem projSuperop_superProp_fixedHamiltonian_eq_zero {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (t s : ℝ) {A₀ : SpinChainOp N d}
    (hA₀ : IsSupportedOn (ltSites N j) A₀) :
    projSuperop (geSites N ((j : ℤ) + 1))
      (superProp (C.fixedHamiltonian j hj0 hjN) t s A₀) = 0 :=
  C.projSuperop_geSites_eq_zero_of_mem j
    (C.superProp_fixedHamiltonian_mem_conservedLeft j hj0 hjN t s
      (C.mem_conservedLeftSubmodule_of_ltSites j hA₀))

/-- Single-site corollary: if $A_x$ is supported on $\{x\}$ with $x < j$, then
$\mathcal{P}_{\ge j + 1}(\overline{\mathcal{U}}_{\mathrm{fix}, j}(t, s)(A_x)) = 0$. -/
theorem projSuperop_superProp_fixedHamiltonian_site_eq_zero {N d : ℕ}
    (C : DisorderedSpinChain N d) {x j : Fin N} (hxj : x < j) (hj0 : 0 < j.1)
    (hjN : j.1 + 1 < N) (t s : ℝ) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) :
    projSuperop (geSites N ((j : ℤ) + 1))
      (superProp (C.fixedHamiltonian j hj0 hjN) t s A_x) = 0 := by
  refine C.projSuperop_superProp_fixedHamiltonian_eq_zero j hj0 hjN t s (hAx.mono fun i hi ↦ ?_)
  rw [Finset.mem_singleton] at hi; subst hi; rw [mem_ltSites]; exact Int.ofNat_lt.2 hxj

end EulerAndExactNoSpreading

end DisorderedSpinChain

end Papers.arxiv_2409_17242
