module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Ayhan, "Strong Forms of Weakly
   e-continuous Functions", arXiv:2405.09294, https://arxiv.org/abs/2405.09294. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09294.Defs

/-!
# Section 4: Basic Properties of Weakly $eR$-Continuous Functions

This module formalizes Section 4 (`sample-BSPM.tex:555-933`) of B. S. Ayhan,
*Strong Forms of Weakly $e$-continuous Functions* (`arXiv:2405.09294v1`).

## Main Results

- **Theorem 4.1** (`sample-BSPM.tex:561-563`):
  `preconnectedSpace_of_isWeaklyERContinuous_surjective` and
  `connectedSpace_of_isWeaklyERContinuous_surjective`.
- **Remark 4.1** (`sample-BSPM.tex:609-611`): `IsClopenT2Space.isERT2Space`.
- **Theorem 4.2** (`sample-BSPM.tex:617-619`):
  `isEClosed_eqLocus_of_isWeaklyERContinuous_of_isWeaklyAContinuous` (and Urysohn wrapper).
- **Theorem 4.3** (`sample-BSPM.tex:652-654`):
  `isERT1Space_of_isWeaklyERContinuous_injective`.
- **Theorem 4.4** (`sample-BSPM.tex:678-680`):
  `isERT2Space_of_isWeaklyERContinuous_injective` (and Urysohn wrapper).
- **Corollary 4.1** (`sample-BSPM.tex:707-709`):
  `isERT2Space_of_isWeaklyClopen_injective` (and Urysohn wrapper).
- **Theorem 4.5** (`sample-BSPM.tex:748-750`) — **Disproof, Non-Vacuity, and Sharp Repairs**:
  `not_forall_isEOpen_prod_of_isERegular`,
  `exists_family_isERContinuous_not_isWeaklyERContinuous_piMap`,
  `exists_family_isWeaklyERContinuous`, `not_forall_isWeaklyERContinuous_piMap`,
  `isWeaklyERContinuous_piMap_of_subsingleton`, and
  `isWeaklyERContinuous_piMap_of_isWeaklyClopen`.
- **Theorem 4.6** (`sample-BSPM.tex:791-793`):
  `isWeaklyERContinuous_of_graphFunction`.
- **Lemma 4.1** (`\label{10}`, `sample-BSPM.tex:816-818`):
  `hasERGraph_iff_forall_exists_disjoint_image_closure`.
- **Theorem 4.7** (`sample-BSPM.tex:824-826`):
  `IsWeaklyERContinuous.hasERGraph` (and Urysohn wrapper).
- **Theorem 4.8** (`sample-BSPM.tex:853-855`):
  `isERT2Space_of_hasERGraph_of_isWeaklyERContinuous_injective`.
- **Theorem 4.9** (`sample-BSPM.tex:887-889`):
  `HasERGraph.isThetaClosed_image_of_isERCompactRelativeTo` and
  `HasERGraph.isThetaClosed_range_of_isERCompactSpace`.
-/

public section

namespace Papers.arxiv_2405_09294

open Set TopologicalSpace PaperLib.TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Section 4.1: Connectedness and Separation Axioms (Theorems 4.1–4.4, Remark 4.1, Cor. 4.1) -/

/-- Helper from Theorem 3.3(1)→(8) (`sample-BSPM.tex:172,580-583`): if $f : X \to Y$ is weakly
$eR$-continuous and $U \subseteq Y$ is open, then
$f^{-1}[U] \subseteq e\text{-}\mathrm{int}_\theta(f^{-1}[\mathrm{cl}(U)])$. -/
private lemma preimage_subset_eThetaInterior_preimage_closure_of_isOpen {f : X → Y}
    (hf : IsWeaklyERContinuous f) {U : Set Y} (hU : IsOpen U) :
    f ⁻¹' U ⊆ eThetaInterior (f ⁻¹' closure U) := fun x hx ↦ by
  obtain ⟨W, hW, hxW, hWU⟩ :=
    isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf x) U hU hx
  exact mem_eThetaInterior_iff_exists_isERegular.mpr ⟨W, hW, hxW, image_subset_iff.mp hWU⟩

/-- Helper for Theorem 4.1 (`sample-BSPM.tex:580-595`): the preimage of a clopen set under a
weakly $eR$-continuous function is $e$-$\theta$-open, hence $e$-open. -/
private lemma isEOpen_preimage_of_isClopen {f : X → Y}
    (hf : IsWeaklyERContinuous f) {A : Set Y} (hA : IsClopen A) :
    IsEOpen (f ⁻¹' A) := by
  have hsub : f ⁻¹' A ⊆ eThetaInterior (f ⁻¹' A) := by
    simpa [hA.1.closure_eq] using
      preimage_subset_eThetaInterior_preimage_closure_of_isOpen hf hA.2
  exact (isEThetaOpen_iff_eThetaInterior_eq.mpr
    (Subset.antisymm (eThetaInterior_subset (f ⁻¹' A)) hsub)).isEOpen

/-- **Theorem 4.1** (preconnected form, `sample-BSPM.tex:561-563`):
If $f : X \to Y$ is a weakly $eR$-continuous surjection and $X$ is $e$-connected, then $Y$ is
preconnected. -/
theorem preconnectedSpace_of_isWeaklyERContinuous_surjective {f : X → Y}
    (hf : IsWeaklyERContinuous f) (hsurj : Function.Surjective f) (hX : IsEConnectedSpace X) :
    PreconnectedSpace Y := by
  refine ⟨fun A B hA hB huniv hAne hBne ↦ ?_⟩
  by_contra hnot
  rw [univ_inter] at hAne hBne hnot
  have hdisj : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
  have hAB_univ : A ∪ B = Set.univ := Subset.antisymm (subset_univ _) huniv
  have hA_eq_compl : A = Bᶜ := Subset.antisymm hdisj.subset_compl_right fun y hyB ↦
    (hAB_univ.symm ▸ mem_univ y).resolve_right hyB
  have hA_clopen : IsClopen A := ⟨hA_eq_compl ▸ hB.isClosed_compl, hA⟩
  have hB_clopen : IsClopen B := ⟨by rw [← compl_compl B, ← hA_eq_compl]; exact hA.isClosed_compl,
    hB⟩
  have hf_union : f ⁻¹' A ∪ f ⁻¹' B = Set.univ := by rw [← preimage_union, hAB_univ, preimage_univ]
  exact isEConnectedSpace_iff.mp hX ⟨f ⁻¹' A, f ⁻¹' B, isEOpen_preimage_of_isClopen hf hA_clopen,
    isEOpen_preimage_of_isClopen hf hB_clopen, hAne.preimage hsurj, hBne.preimage hsurj,
    hdisj.preimage f, hf_union⟩

/-- **Theorem 4.1** (`sample-BSPM.tex:561-563`):
If $f : X \to Y$ is a weakly $eR$-continuous surjection and $X$ is a nonempty $e$-connected
space, then $Y$ is connected. -/
theorem connectedSpace_of_isWeaklyERContinuous_surjective [Nonempty X] {f : X → Y}
    (hf : IsWeaklyERContinuous f) (hsurj : Function.Surjective f) (hX : IsEConnectedSpace X) :
    ConnectedSpace Y :=
  { isPreconnected_univ :=
      (preconnectedSpace_of_isWeaklyERContinuous_surjective hf hsurj hX).isPreconnected_univ
    toNonempty := Nonempty.map f ‹Nonempty X› }

/-- **Remark 4.1** (`sample-BSPM.tex:609-611`):
Every clopen $T_2$ space is $eR$-$T_2$. -/
theorem IsClopenT2Space.isERT2Space (hX : IsClopenT2Space X) : IsERT2Space X :=
  isERT2Space_iff.mpr fun _ _ hxy ↦ by
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isClopenT2Space_iff.mp hX hxy
    exact ⟨U, V, IsClopen.isERegular hU, IsClopen.isERegular hV, hxU, hyV, hUV⟩

/-- **Theorem 4.2** (`sample-BSPM.tex:617-619`):
Let $f : X \to Y$ be weakly $eR$-continuous and $g : X \to Y$ be weakly $a$-continuous. If $Y$
is Urysohn (`T25Space Y`), then $A = \{x \in X \mid f(x) = g(x)\} \in eC(X)$. -/
theorem isEClosed_eqLocus_of_isWeaklyERContinuous_of_isWeaklyAContinuous [T25Space Y]
    {f g : X → Y} (hf : IsWeaklyERContinuous f) (hg : IsWeaklyAContinuous g) :
    IsEClosed {x : X | f x = g x} := by
  set A : Set X := {x : X | f x = g x}
  suffices hEq : eClosure A = A by rw [← hEq]; exact isEClosed_eClosure
  refine Subset.antisymm (fun x hx_cl ↦ by_contra fun hxA ↦ ?_) subset_eClosure
  obtain ⟨V₁, hxV₁, hV₁, V₂, hxV₂, hV₂, hdisj⟩ := exists_open_nhds_disjoint_closure hxA
  obtain ⟨U, hU, hxU, hfU⟩ :=
    isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf x) V₁ hV₁ hxV₁
  obtain ⟨G, hG, hxG, hgG⟩ := isWeaklyAContinuous_iff.mp hg x V₂ hV₂ hxV₂
  obtain ⟨z, ⟨hzG, hzU⟩, hzA⟩ := mem_eClosure_iff.mp hx_cl (G ∩ U)
    (isEOpen_inter_of_isAOpen_isEOpen hG hU.isEOpen) ⟨hxG, hxU⟩
  have hEqz : f z = g z := hzA
  exact hdisj.le_bot ⟨hfU ⟨z, hzU, rfl⟩, hEqz ▸ hgG ⟨z, hzG, rfl⟩⟩

/-- **Theorem 4.2** (explicit `IsUrysohnSpace` wrapper, `sample-BSPM.tex:617-619`):
Let $f : X \to Y$ be weakly $eR$-continuous and $g : X \to Y$ be weakly $a$-continuous. If $Y$
satisfies `IsUrysohnSpace Y`, then $\{x \in X \mid f(x) = g(x)\} \in eC(X)$. -/
theorem isEClosed_eqLocus_of_isWeaklyERContinuous_of_isWeaklyAContinuous_of_isUrysohnSpace
    (hY : IsUrysohnSpace Y) {f g : X → Y}
    (hf : IsWeaklyERContinuous f) (hg : IsWeaklyAContinuous g) :
    IsEClosed {x : X | f x = g x} := by
  have : T25Space Y := isUrysohnSpace_iff_t25Space.mp hY
  exact isEClosed_eqLocus_of_isWeaklyERContinuous_of_isWeaklyAContinuous hf hg

/-- **Theorem 4.3** (`sample-BSPM.tex:652-654`):
Let $f : X \to Y$ be a weakly $eR$-continuous injection. If $Y$ is Hausdorff (`T2Space Y`), then
$X$ is $eR$-$T_1$. -/
theorem isERT1Space_of_isWeaklyERContinuous_injective [T2Space Y] {f : X → Y}
    (hf : IsWeaklyERContinuous f) (hinj : Function.Injective f) :
    IsERT1Space X :=
  isERT1Space_iff.mpr fun x y hxy ↦ by
    obtain ⟨U, V, hU, hV, hfxU, hfyV, hUV⟩ := t2_separation (hinj.ne hxy)
    obtain ⟨A, hA, hxA, hfA⟩ :=
      isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf x) U hU hfxU
    obtain ⟨B, hB, hyB, hfB⟩ :=
      isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf y) V hV hfyV
    exact ⟨A, B, hA, hB, hxA, hyB,
      fun hyA ↦ (hUV.closure_left hV).le_bot ⟨hfA ⟨y, hyA, rfl⟩, hfyV⟩,
      fun hxB ↦ (hUV.closure_right hU).le_bot ⟨hfxU, hfB ⟨x, hxB, rfl⟩⟩⟩

/-- **Theorem 4.4** (`sample-BSPM.tex:678-680`):
Let $f : X \to Y$ be a weakly $eR$-continuous injection. If $Y$ is Urysohn (`T25Space Y`), then
$X$ is $eR$-$T_2$. -/
theorem isERT2Space_of_isWeaklyERContinuous_injective [T25Space Y] {f : X → Y}
    (hf : IsWeaklyERContinuous f) (hinj : Function.Injective f) :
    IsERT2Space X :=
  isERT2Space_iff.mpr fun x y hxy ↦ by
    obtain ⟨U, hfxU, hU, V, hfyV, hV, hUV⟩ := exists_open_nhds_disjoint_closure (hinj.ne hxy)
    obtain ⟨A, hA, hxA, hfA⟩ :=
      isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf x) U hU hfxU
    obtain ⟨B, hB, hyB, hfB⟩ :=
      isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf y) V hV hfyV
    exact ⟨A, B, hA, hB, hxA, hyB,
      disjoint_left.mpr fun z hzA hzB ↦ hUV.le_bot ⟨hfA ⟨z, hzA, rfl⟩, hfB ⟨z, hzB, rfl⟩⟩⟩

/-- **Theorem 4.4** (explicit `IsUrysohnSpace` wrapper, `sample-BSPM.tex:678-680`):
Let $f : X \to Y$ be a weakly $eR$-continuous injection. If $Y$ satisfies `IsUrysohnSpace Y`,
then $X$ is $eR$-$T_2$. -/
theorem isERT2Space_of_isWeaklyERContinuous_injective_of_isUrysohnSpace (hY : IsUrysohnSpace Y)
    {f : X → Y} (hf : IsWeaklyERContinuous f) (hinj : Function.Injective f) :
    IsERT2Space X := by
  have : T25Space Y := isUrysohnSpace_iff_t25Space.mp hY
  exact isERT2Space_of_isWeaklyERContinuous_injective hf hinj

/-- Every weakly clopen function is weakly $eR$-continuous (`sample-BSPM.tex:135-144`). -/
private lemma IsWeaklyClopen.isWeaklyERContinuous {f : X → Y} (hf : IsWeaklyClopen f) :
    IsWeaklyERContinuous f :=
  isWeaklyERContinuous_iff.mpr fun x ↦ isWeaklyERContinuousAt_iff.mpr fun V hV hfxV ↦ by
    obtain ⟨U, hU, hxU, hfU⟩ := isWeaklyClopen_iff.mp hf x V hV hfxV
    exact ⟨U, IsClopen.isERegular hU, hxU, hfU⟩

/-- Every $eR$-continuous function is weakly $eR$-continuous (`sample-BSPM.tex:100-102`). -/
private lemma IsERContinuous.isWeaklyERContinuous {f : X → Y} (hf : IsERContinuous f) :
    IsWeaklyERContinuous f :=
  isWeaklyERContinuous_iff.mpr fun _ ↦ isWeaklyERContinuousAt_iff.mpr fun V hV hxV ↦
    ⟨f ⁻¹' V, isERContinuous_iff.mp hf V hV, hxV,
      (image_preimage_subset f V).trans subset_closure⟩

/-- **Corollary 4.1** (`sample-BSPM.tex:707-709`):
Let $f : X \to Y$ be a weakly clopen injection. If $Y$ is Urysohn (`T25Space Y`), then $X$ is
$eR$-$T_2$. -/
theorem isERT2Space_of_isWeaklyClopen_injective [T25Space Y] {f : X → Y}
    (hf : IsWeaklyClopen f) (hinj : Function.Injective f) :
    IsERT2Space X :=
  isERT2Space_of_isWeaklyERContinuous_injective hf.isWeaklyERContinuous hinj

/-- **Corollary 4.1** (explicit `IsUrysohnSpace` wrapper, `sample-BSPM.tex:707-709`):
Let $f : X \to Y$ be a weakly clopen injection. If $Y$ satisfies `IsUrysohnSpace Y`, then $X$ is
$eR$-$T_2$. -/
theorem isERT2Space_of_isWeaklyClopen_injective_of_isUrysohnSpace (hY : IsUrysohnSpace Y)
    {f : X → Y} (hf : IsWeaklyClopen f) (hinj : Function.Injective f) :
    IsERT2Space X :=
  isERT2Space_of_isWeaklyERContinuous_injective_of_isUrysohnSpace hY hf.isWeaklyERContinuous hinj

/-! ### Section 4.2: Theorem 4.5 — Disproof, Non-Vacuity, and Sharp Repairs -/

/-- Any homeomorphism $e : A \simeq_t B$ commutes with `deltaInterior` under image. -/
private lemma homeomorph_image_deltaInterior {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (S : Set A) :
    e '' deltaInterior S = deltaInterior (e '' S) := by
  ext y
  simp only [mem_image, mem_deltaInterior_iff_exists_isRegularOpen]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨U, hU, hxU, hUS⟩, rfl⟩
    exact ⟨e '' U, (e.isRegularOpen_image).mpr hU, ⟨x, hxU, rfl⟩, image_mono hUS⟩
  · rintro ⟨V, hV, hyV, hVS⟩
    refine ⟨e.symm y, ⟨e ⁻¹' V, (e.isRegularOpen_preimage).mpr hV, ?_, ?_⟩,
      e.apply_symm_apply y⟩
    · change e (e.symm y) ∈ V
      rwa [e.apply_symm_apply]
    · intro z hz
      rcases hVS hz with ⟨w, hwS, hwez⟩
      rwa [← e.injective hwez]

/-- Any homeomorphism $e : A \simeq_t B$ commutes with `deltaClosure` under image. -/
private lemma homeomorph_image_deltaClosure {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (S : Set A) :
    e '' deltaClosure S = deltaClosure (e '' S) := by
  ext y
  simp only [mem_image, mem_deltaClosure_iff_forall_isRegularOpen]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩ V hV hexV
    obtain ⟨z, hzV, hzS⟩ := hx (e ⁻¹' V) ((e.isRegularOpen_preimage).mpr hV) hexV
    exact ⟨e z, hzV, z, hzS, rfl⟩
  · intro hy
    refine ⟨e.symm y, fun U hU hxU ↦ ?_, e.apply_symm_apply y⟩
    obtain ⟨w, ⟨z, hzU, rfl⟩, ⟨z', hz'S, hzz'⟩⟩ :=
      hy (e '' U) ((e.isRegularOpen_image).mpr hU) ⟨e.symm y, hxU, e.apply_symm_apply y⟩
    exact ⟨z, hzU, e.injective hzz' ▸ hz'S⟩

/-- Any homeomorphism $e : A \simeq_t B$ preserves `IsEOpen` under image. -/
private lemma homeomorph_isEOpen_image {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) {S : Set A} (hS : IsEOpen S) :
    IsEOpen (e '' S) := by
  rw [isEOpen_iff]
  calc e '' S
    _ ⊆ e '' (closure (deltaInterior S) ∪ interior (deltaClosure S)) :=
      image_mono (isEOpen_iff.mp hS)
    _ = closure (deltaInterior (e '' S)) ∪ interior (deltaClosure (e '' S)) := by
      rw [image_union, e.image_closure, e.image_interior,
        homeomorph_image_deltaInterior, homeomorph_image_deltaClosure]

/-- Any homeomorphism $e : A \simeq_t B$ preserves `IsEOpen` under preimage. -/
private lemma homeomorph_isEOpen_preimage {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) {U : Set B} (hU : IsEOpen U) :
    IsEOpen (e ⁻¹' U) := by
  rw [← e.image_symm]
  exact homeomorph_isEOpen_image e.symm hU

/-- Any homeomorphism $e : A \simeq_t B$ preserves `IsERegular` under preimage. -/
private lemma homeomorph_isERegular_preimage {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) {U : Set B} (hU : IsERegular U) :
    IsERegular (e ⁻¹' U) :=
  isERegular_iff.mpr ⟨homeomorph_isEOpen_preimage e hU.isEOpen,
    isEClosed_iff.mpr (homeomorph_isEOpen_preimage e (isEClosed_iff.mp hU.isEClosed))⟩

section Counterexample

/-- The indiscrete topology on `Bool` used as the first factor space $X_1$ in the disproof of
Theorem 4.5 (`sample-BSPM.tex:748-787`). -/
private local instance (priority := 2000) indiscreteBoolTop : TopologicalSpace Bool where
  IsOpen s := s.Nonempty → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht hne := by
    rw [hs (hne.mono inter_subset_left), ht (hne.mono inter_subset_right), univ_inter]
  isOpen_sUnion S hS hne := by
    rcases hne with ⟨x, hxs⟩
    rcases mem_sUnion.mp hxs with ⟨s, hsS, hxs'⟩
    exact univ_subset_iff.mp (by rw [← hS s hsS ⟨x, hxs'⟩]; exact subset_sUnion_of_mem hsS)

/-- The 3-point topology $\tau_2 = \{\emptyset, \{0\}, \{1\}, \{0, 1\}, \mathrm{Fin}\ 3\}$ on
`Fin 3` used as the second factor space $X_2$ in the disproof of Theorem 4.5
(`sample-BSPM.tex:748-787`). -/
private local instance (priority := 2000) threePointFin3Top : TopologicalSpace (Fin 3) where
  IsOpen s := (2 : Fin 3) ∈ s → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h2 := by rw [hs h2.1, ht h2.2, univ_inter]
  isOpen_sUnion S hS h2 := by
    rcases mem_sUnion.mp h2 with ⟨s, hsS, h2s⟩
    exact univ_subset_iff.mp (by rw [← hS s hsS h2s]; exact subset_sUnion_of_mem hsS)

/-- In `(Bool, indiscreteBoolTop)`, any nonempty open set is `Set.univ`. -/
private lemma eq_univ_of_isOpen_of_nonempty {s : Set Bool} (hs : IsOpen s) (hne : s.Nonempty) :
    s = Set.univ := hs hne

/-- In `(Fin 3, threePointFin3Top)`, any open set containing `2` is `Set.univ`. -/
private lemma eq_univ_of_isOpen_of_mem_two {s : Set (Fin 3)} (hs : IsOpen s)
    (h2 : (2 : Fin 3) ∈ s) : s = Set.univ := hs h2

/-- Every subset of `(Bool, indiscreteBoolTop)` is $e$-open. -/
private lemma isEOpen_indiscreteBoolTop (A : Set Bool) : IsEOpen A := by
  by_cases hA : A.Nonempty
  · rw [isEOpen_iff]
    intro x _
    apply Or.inr
    have hdcl : deltaClosure A = Set.univ := by
      ext y
      simp only [mem_deltaClosure_iff_forall_isRegularOpen, mem_univ, iff_true]
      intro U hU hyU
      rw [eq_univ_of_isOpen_of_nonempty hU.isOpen ⟨y, hyU⟩, univ_inter]
      exact hA
    rw [hdcl, interior_univ]
    exact mem_univ x
  · rw [not_nonempty_iff_eq_empty.mp hA]
    exact isEOpen_empty

/-- Every subset of `(Bool, indiscreteBoolTop)` is $e$-regular. -/
private lemma isERegular_indiscreteBoolTop (A : Set Bool) : IsERegular A :=
  isERegular_iff.mpr ⟨isEOpen_indiscreteBoolTop A,
    isEClosed_iff.mpr (isEOpen_indiscreteBoolTop Aᶜ)⟩

/-- In `(Fin 3, threePointFin3Top)`, any subset not containing `2` is open. -/
private lemma isOpen_threePointFin3Top_of_not_mem {s : Set (Fin 3)} (h2 : (2 : Fin 3) ∉ s) :
    IsOpen s := fun h ↦ (h2 h).elim

/-- In `(Fin 3, threePointFin3Top)`, `closure {0} = {1}ᶜ`. -/
private lemma closure_zero_threePointFin3Top :
    closure ({0} : Set (Fin 3)) = ({1} : Set (Fin 3))ᶜ := by
  have h1_open : IsOpen ({1} : Set (Fin 3)) := isOpen_threePointFin3Top_of_not_mem (by decide)
  refine Subset.antisymm (closure_minimal (by intro x hx; rw [mem_singleton_iff.mp hx]; decide)
    h1_open.isClosed_compl) fun x hx1 ↦ mem_closure_iff.mpr fun V hV hxV ↦ ?_
  fin_cases x
  · exact ⟨0, hxV, rfl⟩
  · exact (hx1 rfl).elim
  · exact ⟨0, eq_univ_of_isOpen_of_mem_two hV hxV ▸ mem_univ 0, rfl⟩

/-- In `(Fin 3, threePointFin3Top)`, `interior {1}ᶜ = {0}`. -/
private lemma interior_compl_one_threePointFin3Top :
    interior ({1} : Set (Fin 3))ᶜ = ({0} : Set (Fin 3)) := by
  have h0_open : IsOpen ({0} : Set (Fin 3)) := isOpen_threePointFin3Top_of_not_mem (by decide)
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (by intro x hx; rw [mem_singleton_iff.mp hx]; decide) h0_open)
  have hx_ne1 : x ≠ 1 := interior_subset hx
  have hx_ne2 : x ≠ 2 := fun h2 ↦ by
    have h1 : (1 : Fin 3) ∈ interior ({1} : Set (Fin 3))ᶜ := by
      rw [eq_univ_of_isOpen_of_mem_two isOpen_interior (h2 ▸ hx)]
      exact mem_univ 1
    exact interior_subset h1 rfl
  fin_cases x <;> [rfl; exact (hx_ne1 rfl).elim; exact (hx_ne2 rfl).elim]

/-- In `(Fin 3, threePointFin3Top)`, `{0}` is regular open. -/
private lemma isRegularOpen_zero_threePointFin3Top :
    IsRegularOpen ({0} : Set (Fin 3)) := by
  rw [isRegularOpen_iff, closure_zero_threePointFin3Top, interior_compl_one_threePointFin3Top]

/-- In `(Fin 3, threePointFin3Top)`, `closure {1} = {0}ᶜ`. -/
private lemma closure_one_threePointFin3Top :
    closure ({1} : Set (Fin 3)) = ({0} : Set (Fin 3))ᶜ := by
  have h0_open : IsOpen ({0} : Set (Fin 3)) := isOpen_threePointFin3Top_of_not_mem (by decide)
  refine Subset.antisymm (closure_minimal (by intro x hx; rw [mem_singleton_iff.mp hx]; decide)
    h0_open.isClosed_compl) fun x hx0 ↦ mem_closure_iff.mpr fun V hV hxV ↦ ?_
  fin_cases x
  · exact (hx0 rfl).elim
  · exact ⟨1, hxV, rfl⟩
  · exact ⟨1, eq_univ_of_isOpen_of_mem_two hV hxV ▸ mem_univ 1, rfl⟩

/-- In `(Fin 3, threePointFin3Top)`, `interior {0}ᶜ = {1}`. -/
private lemma interior_compl_zero_threePointFin3Top :
    interior ({0} : Set (Fin 3))ᶜ = ({1} : Set (Fin 3)) := by
  have h1_open : IsOpen ({1} : Set (Fin 3)) := isOpen_threePointFin3Top_of_not_mem (by decide)
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (by intro x hx; rw [mem_singleton_iff.mp hx]; decide) h1_open)
  have hx_ne0 : x ≠ 0 := interior_subset hx
  have hx_ne2 : x ≠ 2 := fun h2 ↦ by
    have h0 : (0 : Fin 3) ∈ interior ({0} : Set (Fin 3))ᶜ := by
      rw [eq_univ_of_isOpen_of_mem_two isOpen_interior (h2 ▸ hx)]
      exact mem_univ 0
    exact interior_subset h0 rfl
  fin_cases x <;> [exact (hx_ne0 rfl).elim; rfl; exact (hx_ne2 rfl).elim]

/-- In `(Fin 3, threePointFin3Top)`, `{1}ᶜ = {0, 2}` is $e$-regular. -/
private lemma isERegular_compl_one_threePointFin3Top :
    IsERegular ({1} : Set (Fin 3))ᶜ := by
  have h1_open : IsOpen ({1} : Set (Fin 3)) := isOpen_threePointFin3Top_of_not_mem (by decide)
  have h0_sub_dint : ({0} : Set (Fin 3)) ⊆ deltaInterior ({1} : Set (Fin 3))ᶜ := fun x hx ↦ by
    rw [mem_singleton_iff.mp hx, mem_deltaInterior_iff_exists_isRegularOpen]
    exact ⟨{0}, isRegularOpen_zero_threePointFin3Top, rfl,
      by intro y hy; rw [mem_singleton_iff.mp hy]; decide⟩
  have h_eopen : IsEOpen ({1} : Set (Fin 3))ᶜ := by
    rw [isEOpen_iff]
    have hcl := closure_mono h0_sub_dint
    rw [closure_zero_threePointFin3Top] at hcl
    exact hcl.trans subset_union_left
  exact isERegular_iff.mpr ⟨h_eopen, h1_open.isClosed_compl.isEClosed⟩

/-- In the product `(Bool, indiscreteBoolTop) × (Fin 3, threePointFin3Top)`, no $e$-open subset
$S \subseteq \{\mathrm{false}\} \times^s \{1\}^c$ can contain $(\mathrm{false}, 2)$. -/
private lemma not_mem_of_isEOpen_subset_prod_counterexample
    {S : Set (Bool × Fin 3)}
    (hS_sub : S ⊆ ({false} : Set Bool) ×ˢ ({1} : Set (Fin 3))ᶜ)
    (hS_eopen : IsEOpen S) :
    (false, (2 : Fin 3)) ∉ S := by
  intro hmem
  have hdint_empty : deltaInterior S = ∅ := by
    ext ⟨b, y⟩
    simp only [mem_deltaInterior_iff_exists_isRegularOpen, mem_empty_iff_false, iff_false]
    rintro ⟨U, hU, hbyU, hUS⟩
    obtain ⟨A, B, hA, _, hbA, hyB, hAB⟩ := isOpen_prod_iff.mp hU.isOpen b y hbyU
    have hA_univ : A = Set.univ := eq_univ_of_isOpen_of_nonempty hA ⟨b, hbA⟩
    have htrue : (true, y) ∈ S := hUS (hAB ⟨hA_univ ▸ mem_univ true, hyB⟩)
    exact Bool.noConfusion (hS_sub htrue).1
  have hR_reg : IsRegularOpen ((Set.univ : Set Bool) ×ˢ ({1} : Set (Fin 3))) := by
    rw [isRegularOpen_iff, closure_prod_eq, interior_prod_eq, closure_univ, interior_univ,
      closure_one_threePointFin3Top, interior_compl_zero_threePointFin3Top]
  have hdcl_sub : deltaClosure S ⊆ (Set.univ : Set Bool) ×ˢ ({1} : Set (Fin 3))ᶜ := by
    rintro ⟨b, y⟩ hby
    refine ⟨mem_univ b, fun hy1 ↦ ?_⟩
    rw [mem_singleton_iff] at hy1
    subst hy1
    obtain ⟨⟨b', y'⟩, ⟨_, hy'1⟩, hby'S⟩ :=
      mem_deltaClosure_iff_forall_isRegularOpen.mp hby
        ((Set.univ : Set Bool) ×ˢ ({1} : Set (Fin 3))) hR_reg ⟨mem_univ b, rfl⟩
    exact (hS_sub hby'S).2 hy'1
  have hint_sub : interior (deltaClosure S) ⊆ (Set.univ : Set Bool) ×ˢ ({0} : Set (Fin 3)) := by
    calc interior (deltaClosure S)
      _ ⊆ interior ((Set.univ : Set Bool) ×ˢ ({1} : Set (Fin 3))ᶜ) := interior_mono hdcl_sub
      _ = (Set.univ : Set Bool) ×ˢ ({0} : Set (Fin 3)) := by
        rw [interior_prod_eq, interior_univ, interior_compl_one_threePointFin3Top]
  rcases isEOpen_iff.mp hS_eopen hmem with hcl | hint
  · simp [hdint_empty] at hcl
  · exact absurd (hint_sub hint).2 (by decide)

/-- **Disproof of the product lemma underlying Theorem 4.5** (`sample-BSPM.tex:780`):
The product $U_1 \times^s U_2$ of two $e$-regular sets $U_1 \in eR(X_1)$ and $U_2 \in eR(X_2)$
need not even be $e$-open in $X_1 \times X_2$. -/
theorem not_forall_isEOpen_prod_of_isERegular :
    ¬ ∀ (X₁ X₂ : Type) [TopologicalSpace X₁] [TopologicalSpace X₂]
      (U₁ : Set X₁) (U₂ : Set X₂), IsERegular U₁ → IsERegular U₂ → IsEOpen (U₁ ×ˢ U₂) := by
  intro h
  have hprod : IsEOpen (({false} : Set Bool) ×ˢ ({1} : Set (Fin 3))ᶜ) :=
    h Bool (Fin 3) {false} {1}ᶜ
      (isERegular_indiscreteBoolTop {false})
      isERegular_compl_one_threePointFin3Top
  exact not_mem_of_isEOpen_subset_prod_counterexample Subset.rfl hprod ⟨rfl, by decide⟩

/-- Indexed family of spaces $X_b$ over `Bool` for the Theorem 4.5 counterexample. -/
private abbrev counterexampleX : Bool → Type
  | false => Bool
  | true => Fin 3

/-- Indexed family of topologies on `counterexampleX`. -/
private local instance (priority := 2000) instTopologicalSpaceCounterexampleX :
    ∀ b : Bool, TopologicalSpace (counterexampleX b)
  | false => indiscreteBoolTop
  | true => threePointFin3Top

/-- Homeomorphism between `(∀ b : Bool, counterexampleX b)` and `Bool × Fin 3`. -/
private def counterexamplePiHomeomorph :
    (∀ b : Bool, counterexampleX b) ≃ₜ Bool × Fin 3 where
  toFun x := (x false, x true)
  invFun p b := match b with | false => p.1 | true => p.2
  left_inv x := by funext b; cases b <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  continuous_toFun := Continuous.prodMk (continuous_apply false) (continuous_apply true)
  continuous_invFun := continuous_pi fun b ↦ by cases b <;> [exact continuous_fst;
    exact continuous_snd]

/-- Explicit counterexample family $f_b : X_b \to \mathrm{Fin}\ 2$ for Theorem 4.5
(`sample-BSPM.tex:748-750`). -/
private def counterexampleF : ∀ b : Bool, counterexampleX b → Fin 2
  | false => fun b ↦ if b then 1 else 0
  | true => fun i ↦ if i = 1 then 1 else 0

/-- Every component of `counterexampleF` is $eR$-continuous. -/
private lemma isERContinuous_counterexampleF (b : Bool) : IsERContinuous (counterexampleF b) := by
  rw [isERContinuous_iff]
  intro V _
  cases b
  · exact isERegular_indiscreteBoolTop _
  · by_cases h0 : (0 : Fin 2) ∈ V <;> by_cases h1 : (1 : Fin 2) ∈ V
    · convert isERegular_univ using 1
      ext i; simp only [counterexampleF, mem_preimage, mem_univ, iff_true]
      split_ifs <;> assumption
    · convert isERegular_compl_one_threePointFin3Top using 1
      ext i; simp only [counterexampleF, mem_preimage, mem_compl_iff, mem_singleton_iff]
      split_ifs with hi
      · exact ⟨fun hV ↦ (h1 hV).elim, fun hne ↦ (hne hi).elim⟩
      · exact ⟨fun _ ↦ hi, fun _ ↦ h0⟩
    · convert isERegular_compl_iff.mp isERegular_compl_one_threePointFin3Top using 1
      ext i; simp only [counterexampleF, mem_preimage, mem_singleton_iff]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ h1⟩
      · exact ⟨fun hV ↦ (h0 hV).elim, fun hEq ↦ (hi hEq).elim⟩
    · convert isERegular_empty using 1
      ext i; simp only [counterexampleF, mem_preimage, mem_empty_iff_false, iff_false]
      split_ifs <;> assumption

/-- **Simultaneous Disproof and Standing-Hypothesis Non-Vacuity for Theorem 4.5**
(`sample-BSPM.tex:748-750`):
There exists an indexed family of topological spaces $\{X_i\}_{i \in I}, \{Y_i\}_{i \in I}$ and
functions $f_i : X_i \to Y_i$ such that every $f_i$ is $eR$-continuous (and hence weakly
$eR$-continuous, satisfying all standing and local hypotheses of Theorem 4.5), yet the product
map `Pi.map f` is not weakly $eR$-continuous. -/
theorem exists_family_isERContinuous_not_isWeaklyERContinuous_piMap :
    ∃ (I : Type) (X Y : I → Type) (_ : ∀ i, TopologicalSpace (X i))
      (_ : ∀ i, TopologicalSpace (Y i)) (f : ∀ i, X i → Y i),
      (∀ i, IsERContinuous (f i)) ∧ (∀ i, IsWeaklyERContinuous (f i)) ∧
        ¬ IsWeaklyERContinuous (Pi.map f) := by
  let Y : Bool → Type := fun _ ↦ Fin 2
  refine ⟨Bool, counterexampleX, Y, instTopologicalSpaceCounterexampleX, inferInstance,
    counterexampleF, isERContinuous_counterexampleF,
    fun b ↦ (isERContinuous_counterexampleF b).isWeaklyERContinuous, ?_⟩
  intro hpi
  let x₀ : ∀ b : Bool, counterexampleX b := fun b ↦ match b with | false => false | true => 2
  let V₀ : Set (∀ b : Bool, Y b) := {y | y false = 0 ∧ y true = 0}
  obtain ⟨U, hU_reg, hx₀U, hU_sub⟩ :=
    isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hpi x₀) V₀
      (isOpen_discrete V₀) ⟨rfl, rfl⟩
  rw [(isClosed_discrete V₀).closure_eq] at hU_sub
  have himg_eopen : IsEOpen (counterexamplePiHomeomorph '' U) :=
    homeomorph_isEOpen_image counterexamplePiHomeomorph hU_reg.isEOpen
  have himg_sub :
      counterexamplePiHomeomorph '' U ⊆ ({false} : Set Bool) ×ˢ ({1} : Set (Fin 3))ᶜ := by
    rintro ⟨b, i⟩ ⟨x, hxU, hEq⟩
    have hfx : Pi.map counterexampleF x ∈ V₀ := hU_sub ⟨x, hxU, rfl⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · have h0 : (if x false = true then (1 : Fin 2) else 0) = 0 := hfx.1
      cases hxf : x false
      · rfl
      · rw [hxf] at h0
        exact absurd h0 (by decide)
    · intro hi1
      have hi1' : x true = (1 : Fin 3) := hi1
      have h1 : (if x true = 1 then (1 : Fin 2) else 0) = 0 := hfx.2
      rw [ite_eq_left_iff.mpr fun h ↦ (h hi1').elim] at h1
      exact absurd h1 (by decide)
  exact not_mem_of_isEOpen_subset_prod_counterexample himg_sub himg_eopen ⟨x₀, hx₀U, rfl⟩

/-- **Standing-Hypothesis Non-Vacuity for Theorem 4.5** (`sample-BSPM.tex:748-750`):
There exists a non-trivial multi-factor family ($I = \mathrm{Bool}$) of topological spaces
$\{X_i\}_{i \in I}, \{Y_i\}_{i \in I}$ and functions $f_i : X_i \to Y_i$ satisfying the hypotheses
of Theorem 4.5 (`∀ i, IsWeaklyERContinuous (f i)`). -/
theorem exists_family_isWeaklyERContinuous :
    ∃ (I : Type) (_ : Nontrivial I) (X Y : I → Type) (_ : ∀ i, TopologicalSpace (X i))
      (_ : ∀ i, TopologicalSpace (Y i)) (f : ∀ i, X i → Y i),
      ∀ i, IsWeaklyERContinuous (f i) :=
  ⟨Bool, inferInstance, counterexampleX, fun _ ↦ Fin 2,
    instTopologicalSpaceCounterexampleX, inferInstance, counterexampleF,
    fun b ↦ (isERContinuous_counterexampleF b).isWeaklyERContinuous⟩

end Counterexample

/-- **Disproof of Theorem 4.5** (`sample-BSPM.tex:748-750`):
It is not true in general that the product map `Pi.map f` of a family of weakly $eR$-continuous
functions $f_i : X_i \to Y_i$ is weakly $eR$-continuous. -/
theorem not_forall_isWeaklyERContinuous_piMap :
    ¬ ∀ (I : Type) (X Y : I → Type) [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
      (f : ∀ i, X i → Y i),
      (∀ i, IsWeaklyERContinuous (f i)) → IsWeaklyERContinuous (Pi.map f) := by
  intro h
  obtain ⟨I, X, Y, tX, tY, f, _, hweak, hnot⟩ :=
    exists_family_isERContinuous_not_isWeaklyERContinuous_piMap
  exact hnot (@h I X Y tX tY f hweak)

/-- For a `Subsingleton` index type $I$ and an element $i_0 \in I$, the evaluation map
$x \mapsto x\ i_0$ is a homeomorphism `(∀ i : I, Z i) ≃ₜ Z i₀`. -/
private def subsingletonPiHomeomorph {I : Type*} [Subsingleton I] (Z : I → Type*)
    [∀ i, TopologicalSpace (Z i)] (i₀ : I) :
    (∀ i, Z i) ≃ₜ Z i₀ where
  toFun x := x i₀
  invFun z i := Subsingleton.elim i₀ i ▸ z
  left_inv x := by funext i; cases Subsingleton.elim i₀ i; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_apply i₀
  continuous_invFun := continuous_pi fun i ↦ by cases Subsingleton.elim i₀ i; exact continuous_id

/-- **Sharp Repair 1 of Theorem 4.5** (`sample-BSPM.tex:748-750`):
When the index set $I$ is a `Subsingleton` ($|I| \le 1$), the product map `Pi.map f` of any family
of weakly $eR$-continuous functions $f_i : X_i \to Y_i$ is weakly $eR$-continuous. -/
theorem isWeaklyERContinuous_piMap_of_subsingleton {I : Type*} [Subsingleton I]
    {X Y : I → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ i, IsWeaklyERContinuous (f i)) :
    IsWeaklyERContinuous (Pi.map f) := by
  rw [isWeaklyERContinuous_iff]
  intro x
  rw [isWeaklyERContinuousAt_iff]
  intro V hV hfxV
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    let eX : (∀ i, X i) ≃ₜ X i₀ := subsingletonPiHomeomorph X i₀
    let eY : (∀ i, Y i) ≃ₜ Y i₀ := subsingletonPiHomeomorph Y i₀
    have hV' : IsOpen (eY.symm ⁻¹' V) := hV.preimage eY.symm.continuous
    have hEq_symm : ∀ z : ∀ i, X i, eY.symm (f i₀ (z i₀)) = Pi.map f z := fun z ↦ by
      funext j; cases Subsingleton.elim i₀ j; rfl
    have hfx₀ : f i₀ (x i₀) ∈ eY.symm ⁻¹' V := by
      change eY.symm (f i₀ (x i₀)) ∈ V; rwa [hEq_symm x]
    obtain ⟨U₀, hU₀_reg, hxU₀, hfU₀⟩ :=
      isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp (hf i₀) (x i₀))
        (eY.symm ⁻¹' V) hV' hfx₀
    refine ⟨eX ⁻¹' U₀, homeomorph_isERegular_preimage eX hU₀_reg, hxU₀, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hfz : f i₀ (z i₀) ∈ closure (eY.symm ⁻¹' V) := hfU₀ ⟨z i₀, hz, rfl⟩
    rw [← eY.symm.preimage_closure] at hfz
    change eY.symm (f i₀ (z i₀)) ∈ closure V at hfz
    rwa [hEq_symm z] at hfz
  · refine ⟨Set.univ, isERegular_univ, mem_univ x, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    rw [show z = x from funext fun i ↦ (hI ⟨i⟩).elim]
    exact subset_closure hfxV

/-- The product map `Pi.map f` of a family of weakly clopen functions is weakly clopen. -/
theorem IsWeaklyClopen.piMap {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ i, IsWeaklyClopen (f i)) :
    IsWeaklyClopen (Pi.map f) := by
  rw [isWeaklyClopen_iff]
  intro x V hV hfxV
  obtain ⟨J, W, hW, hWV⟩ := isOpen_pi_iff.mp hV (Pi.map f x) hfxV
  classical
  have hchoose : ∀ i : I, ∃ U : Set (X i), IsClopen U ∧ x i ∈ U ∧
      (i ∈ J → f i '' U ⊆ closure (W i)) := fun i ↦ by
    by_cases hi : i ∈ J
    · obtain ⟨U, hU, hxiU, hfU⟩ :=
        isWeaklyClopen_iff.mp (hf i) (x i) (W i) (hW i hi).1 (hW i hi).2
      exact ⟨U, hU, hxiU, fun _ ↦ hfU⟩
    · exact ⟨Set.univ, isClopen_univ, mem_univ (x i), fun h ↦ (hi h).elim⟩
  choose U hU_clopen hxU hfU using hchoose
  have hpi_clopen : IsClopen ((↑J : Set I).pi U) :=
    ⟨isClosed_set_pi fun i _ ↦ (hU_clopen i).1,
      isOpen_set_pi J.finite_toSet fun i _ ↦ (hU_clopen i).2⟩
  refine ⟨(↑J : Set I).pi U, hpi_clopen, fun i _ ↦ hxU i, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hmem_pi_cl : Pi.map f z ∈ (↑J : Set I).pi (fun i ↦ closure (W i)) :=
    fun i hi ↦ hfU i hi ⟨z i, hz i hi, rfl⟩
  rw [← closure_pi_set] at hmem_pi_cl
  exact closure_mono hWV hmem_pi_cl

/-- **Sharp Repair 2 of Theorem 4.5** (`sample-BSPM.tex:748-750`):
For an arbitrary index set $I$, if each $f_i : X_i \to Y_i$ is weakly clopen (since finite
cylinder products of clopen sets are clopen, hence $e$-regular), then the product map `Pi.map f`
is weakly clopen and therefore weakly $eR$-continuous. -/
theorem isWeaklyERContinuous_piMap_of_isWeaklyClopen {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ i, IsWeaklyClopen (f i)) :
    IsWeaklyERContinuous (Pi.map f) :=
  (IsWeaklyClopen.piMap hf).isWeaklyERContinuous

/-! ### Section 4.3: Graph Functions, $er$-Graphs, and $eR$-Compactness -/

/-- **Theorem 4.6** (`sample-BSPM.tex:791-793`):
Let $f : X \to Y$ be a function. If the graph function $g : X \to X \times Y$, $x \mapsto (x, f(x))$
is weakly $eR$-continuous, then $f$ is weakly $eR$-continuous. -/
theorem isWeaklyERContinuous_of_graphFunction {f : X → Y}
    (hg : IsWeaklyERContinuous (graphFunction f)) :
    IsWeaklyERContinuous f := by
  rw [isWeaklyERContinuous_iff]
  intro x
  rw [isWeaklyERContinuousAt_iff]
  intro V hV hfxV
  have hgx_mem : graphFunction f x ∈ (Set.univ : Set X) ×ˢ V := by
    rw [graphFunction_apply]; exact ⟨mem_univ x, hfxV⟩
  obtain ⟨U, hU, hxU, hgU⟩ :=
    isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hg x)
      ((Set.univ : Set X) ×ˢ V) (isOpen_univ.prod hV) hgx_mem
  rw [closure_prod_eq, closure_univ] at hgU
  refine ⟨U, hU, hxU, ?_⟩
  rintro _ ⟨z, hzU, rfl⟩
  have hgz : graphFunction f z ∈ (Set.univ : Set X) ×ˢ closure V := hgU ⟨z, hzU, rfl⟩
  rw [graphFunction_apply] at hgz
  exact hgz.2

/-- **Lemma 4.1** (`\label{10}`, `sample-BSPM.tex:816-818`):
A function $f : X \to Y$ has an $er$-graph if and only if for all $(x, y) \notin G(f)$, there
exist $U \in eR(X, x)$ and $V \in O(Y, y)$ such that $f[U] \cap \mathrm{cl}(V) = \emptyset$. -/
theorem hasERGraph_iff_forall_exists_disjoint_image_closure {f : X → Y} :
    HasERGraph f ↔ ∀ x : X, ∀ y : Y, (x, y) ∉ functionGraph f →
      ∃ U : Set X, ∃ V : Set Y, IsERegular U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
        f '' U ∩ closure V = ∅ := by
  rw [hasERGraph_iff]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦
    exists₂_congr fun U V ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [← not_nonempty_iff_eq_empty]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨z, w⟩, ⟨hzU, hwV⟩, hzwG⟩
    exact ⟨w, ⟨z, hzU, (mem_functionGraph_iff.mp hzwG).symm⟩, hwV⟩
  · rintro ⟨w, ⟨z, hzU, rfl⟩, hfzV⟩
    exact ⟨(z, f z), ⟨hzU, hfzV⟩, mem_functionGraph_iff.mpr rfl⟩

/-- **Theorem 4.7** (`sample-BSPM.tex:824-826`):
If $f : X \to Y$ is weakly $eR$-continuous and $Y$ is a Urysohn space (`T25Space Y`), then $G(f)$
is an $er$-graph. -/
theorem IsWeaklyERContinuous.hasERGraph [T25Space Y] {f : X → Y}
    (hf : IsWeaklyERContinuous f) :
    HasERGraph f := by
  rw [hasERGraph_iff_forall_exists_disjoint_image_closure]
  intro x y hxy
  have hne : f x ≠ y := fun h ↦ hxy (mem_functionGraph_iff.mpr h.symm)
  obtain ⟨A, hfxA, hA, B, hyB, hB, hAB⟩ := exists_open_nhds_disjoint_closure hne
  obtain ⟨G, hG, hxG, hfG⟩ :=
    isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf x) A hA hfxA
  exact ⟨G, B, hG, hxG, hB, hyB, disjoint_iff_inter_eq_empty.mp (hAB.mono_left hfG)⟩

/-- **Theorem 4.7** (explicit `IsUrysohnSpace` wrapper, `sample-BSPM.tex:824-826`):
If $f : X \to Y$ is weakly $eR$-continuous and $Y$ satisfies `IsUrysohnSpace Y`, then $G(f)$ is an
$er$-graph. -/
theorem IsWeaklyERContinuous.hasERGraph_of_isUrysohnSpace (hY : IsUrysohnSpace Y) {f : X → Y}
    (hf : IsWeaklyERContinuous f) :
    HasERGraph f := by
  have : T25Space Y := isUrysohnSpace_iff_t25Space.mp hY
  exact hf.hasERGraph

/-- **Theorem 4.8** (`sample-BSPM.tex:853-855`):
If $f : X \to Y$ has an $er$-graph and is a weakly $eR$-continuous injection, then $X$ is
$eR$-$T_2$. -/
theorem isERT2Space_of_hasERGraph_of_isWeaklyERContinuous_injective {f : X → Y}
    (hG : HasERGraph f) (hf : IsWeaklyERContinuous f) (hinj : Function.Injective f) :
    IsERT2Space X := by
  rw [isERT2Space_iff]
  intro x y hxy
  have hnotG : (x, f y) ∉ functionGraph f :=
    fun h ↦ (hinj.ne hxy).symm (mem_functionGraph_iff.mp h)
  obtain ⟨U, V, hU, hxU, hV, hfyV, hUV_empty⟩ :=
    hasERGraph_iff_forall_exists_disjoint_image_closure.mp hG x (f y) hnotG
  obtain ⟨W, hW, hyW, hfW⟩ :=
    isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf y) V hV hfyV
  refine ⟨U, W, hU, hW, hxU, hyW, disjoint_left.mpr fun z hzU hzW ↦ ?_⟩
  have hmem : f z ∈ f '' U ∩ closure V := ⟨⟨z, hzU, rfl⟩, hfW ⟨z, hzW, rfl⟩⟩
  rwa [hUV_empty] at hmem

/-- **Theorem 4.9** (`sample-BSPM.tex:887-889`):
Let $f : X \to Y$ be a function having an $er$-graph $G(f)$. Then $f[K]$ is $\theta$-closed in $Y$
for every subset $K \subseteq X$ that is $eR$-compact relative to $X$. -/
theorem HasERGraph.isThetaClosed_image_of_isERCompactRelativeTo {f : X → Y}
    (hG : HasERGraph f) {K : Set X} (hK : IsERCompactRelativeTo K) :
    IsThetaClosed (f '' K) := by
  rw [isThetaClosed_iff_thetaClosure_eq]
  refine Subset.antisymm (fun y hy_cl ↦ by_contra fun hy_not ↦ ?_)
    (subset_thetaClosure (f '' K))
  have hsep : ∀ x : K, ∃ U : Set X, ∃ V : Set Y,
      IsERegular U ∧ x.1 ∈ U ∧ IsOpen V ∧ y ∈ V ∧ f '' U ∩ closure V = ∅ := fun x ↦
    hasERGraph_iff_forall_exists_disjoint_image_closure.mp hG x.1 y fun hG_mem ↦
      hy_not ⟨x.1, x.2, (mem_functionGraph_iff.mp hG_mem).symm⟩
  choose U V hU_reg hxU hV_open hyV hUV_empty using hsep
  have hcov : K ⊆ ⋃ x : K, U x := fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hxU ⟨z, hz⟩⟩
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subfamily U hU_reg hcov
  obtain ⟨w, hw_cl, z, hzK, rfl⟩ := mem_thetaClosure_iff.mp hy_cl (⋂ x ∈ t, V x)
    (isOpen_biInter_finset fun x _ ↦ hV_open x) (mem_iInter₂.mpr fun x _ ↦ hyV x)
  rcases mem_iUnion₂.mp (ht_cov hzK) with ⟨x, hxt, hzUx⟩
  have hmem : f z ∈ f '' U x ∩ closure (V x) :=
    ⟨⟨z, hzUx, rfl⟩, closure_mono (iInter₂_subset x hxt) hw_cl⟩
  rwa [hUV_empty x] at hmem

/-- **Corollary to Theorem 4.9** (`sample-BSPM.tex:887-889`):
If $X$ is an $eR$-compact space and $f : X \to Y$ has an $er$-graph, then $\mathrm{range}(f)$ is
$\theta$-closed in $Y$. -/
theorem HasERGraph.isThetaClosed_range_of_isERCompactSpace {f : X → Y}
    (hG : HasERGraph f) (hX : IsERCompactSpace X) :
    IsThetaClosed (Set.range f) := by
  rw [← image_univ]
  exact hG.isThetaClosed_image_of_isERCompactRelativeTo (isERCompactSpace_iff.mp hX)

end Papers.arxiv_2405_09294
