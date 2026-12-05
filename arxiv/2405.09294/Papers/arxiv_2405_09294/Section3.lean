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
# Section 3: $eR$-Continuity and Weakly $eR$-Continuity

This module formalizes Section 3 (`sample-BSPM.tex:89-479`) of B. S. Ayhan,
*Strong Forms of Weakly $e$-continuous Functions* (`arXiv:2405.09294v1`).

## Main Results

- **Theorem 3.1** (`sample-BSPM.tex:100-102`): `IsERContinuous.isWeaklyERContinuous`.
- **Theorem 3.2** (`sample-BSPM.tex:124-126`): `IsERContinuous.isEContinuous`.
- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:132-145`): all implication arrows in the diagram of
  generalized continuity classes.
- **Theorem 3.3** (`\label{3}`, `sample-BSPM.tex:162-175`): all 11 equivalent characterizations of
  weakly $eR$-continuous functions (`isWeaklyERContinuous_tfae` and individual equivalences).
- **Theorem 3.4** (`sample-BSPM.tex:349-351`): `IsContraEThetaContinuous.isWeaklyERContinuous`.
- **Theorem 3.5** (`\label{4}`, `sample-BSPM.tex:364-368`):
  `isWeaklyERContinuousAt_iff_mem_eThetaInterior` and
  `isWeaklyERContinuousAt_iff_mem_eThetaInterior_nhds`.
- **Theorem 3.6** (`sample-BSPM.tex:400-402`):
  `IsWeaklyERContinuousAt.exists_isEOpen_subset_eThetaClosure`.
- **Theorem 3.7** (`sample-BSPM.tex:423-425`):
  `isWeaklyERContinuous_of_forall_isEThetaClosed_preimage_thetaClosure`.
- **Theorem 3.8** (`\label{b}`, `sample-BSPM.tex:435-439`):
  `IsWeaklyERContinuous.isEThetaOpen_preimage_of_isThetaOpen`,
  `IsWeaklyERContinuous.isEThetaClosed_preimage_of_isThetaClosed`, and
  `IsWeaklyERContinuous.isEThetaOpen_and_isEThetaClosed_preimage`.
- **Theorem 3.9** (`\label{6}`, `sample-BSPM.tex:445-447`):
  `isStronglyThetaEContinuous_iff_forall_exists_isERegular`.
- **Theorem 3.10** (`sample-BSPM.tex:449-453`):
  `isWeaklyERContinuous_iff_isStronglyThetaEContinuous`.
-/

public section

namespace Papers.arxiv_2405_09294

open Set TopologicalSpace PaperLib.TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Theorems 3.1 and 3.2 (`sample-BSPM.tex:100-130`) -/

/-- **Theorem 3.1** (`sample-BSPM.tex:100-102`):
Let $f : X \to Y$ be a function. If $f$ is $eR$-continuous, then $f$ is weakly $eR$-continuous. -/
theorem IsERContinuous.isWeaklyERContinuous {f : X → Y} (hf : IsERContinuous f) :
    IsWeaklyERContinuous f := by
  rw [isWeaklyERContinuous_iff]
  intro x
  rw [isWeaklyERContinuousAt_iff]
  intro V hV hfxV
  exact ⟨f ⁻¹' V, isERContinuous_iff.mp hf V hV, hfxV,
    (image_preimage_subset f V).trans subset_closure⟩

/-- **Theorem 3.2** (`sample-BSPM.tex:124-126`):
Let $f : X \to Y$ be a function. If $f$ is $eR$-continuous, then $f$ is $e$-continuous. -/
theorem IsERContinuous.isEContinuous {f : X → Y} (hf : IsERContinuous f) :
    IsEContinuous f :=
  isEContinuous_iff.mpr fun V hV ↦ (isERContinuous_iff.mp hf V hV).isEOpen

/-! ### Remark 3.1 (`\label{q}`, `sample-BSPM.tex:132-145`): Implication Diagram -/

private theorem isBOpen_of_isPreopen {s : Set X} (hs : IsPreopen s) : IsBOpen s :=
  isBOpen_iff.mpr ((isPreopen_iff.mp hs).trans subset_union_right)

private theorem isBClosed_of_isPreclosed {s : Set X} (hs : IsPreclosed s) : IsBClosed s :=
  isBClosed_iff.mpr (isBOpen_of_isPreopen (isPreclosed_iff.mp hs))

private theorem bClosure_subset_preClosure (U : Set X) : bClosure U ⊆ preClosure U :=
  bClosure_minimal subset_preClosure (isBClosed_of_isPreclosed isPreclosed_preClosure)

private theorem isEOpen_of_isPreopen {s : Set X} (hs : IsPreopen s) : IsEOpen s :=
  isEOpen_iff.mpr ((isPreopen_iff.mp hs).trans
    ((interior_mono closure_subset_deltaClosure).trans subset_union_right))

private theorem isEClosed_of_isPreclosed {s : Set X} (hs : IsPreclosed s) : IsEClosed s :=
  isEClosed_iff.mpr (isEOpen_of_isPreopen (isPreclosed_iff.mp hs))

private theorem eClosure_subset_preClosure (U : Set X) : eClosure U ⊆ preClosure U :=
  eClosure_minimal subset_preClosure (isEClosed_of_isPreclosed isPreclosed_preClosure)

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:136-138`):
Every strongly $\theta$-continuous function is strongly $\theta$-semicontinuous. -/
theorem IsStronglyThetaContinuous.isStronglyThetaSemiContinuous {f : X → Y}
    (hf : IsStronglyThetaContinuous f) : IsStronglyThetaSemiContinuous f := by
  rw [isStronglyThetaSemiContinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isStronglyThetaContinuous_iff.mp hf x V hV hfxV
  refine ⟨U, hU.isSemiOpen, hxU, ?_⟩
  exact (image_mono (semiClosure_minimal subset_closure isClosed_closure.isSemiClosed)).trans hfU

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:138-140`):
Every strongly $\theta$-continuous function is strongly $\theta$-precontinuous. -/
theorem IsStronglyThetaContinuous.isStronglyThetaPrecontinuous {f : X → Y}
    (hf : IsStronglyThetaContinuous f) : IsStronglyThetaPrecontinuous f := by
  rw [isStronglyThetaPrecontinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isStronglyThetaContinuous_iff.mp hf x V hV hfxV
  exact ⟨U, hU.isPreopen, hxU, (image_mono preClosure_subset_closure).trans hfU⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:136-138`):
Every strongly $\theta$-semicontinuous function is strongly $\theta$-$b$-continuous. -/
theorem IsStronglyThetaSemiContinuous.isStronglyThetaBContinuous {f : X → Y}
    (hf : IsStronglyThetaSemiContinuous f) : IsStronglyThetaBContinuous f := by
  rw [isStronglyThetaBContinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isStronglyThetaSemiContinuous_iff.mp hf x V hV hfxV
  refine ⟨U, hU.isBOpen, hxU, ?_⟩
  exact (image_mono (bClosure_minimal subset_semiClosure isSemiClosed_semiClosure.isBClosed)).trans
    hfU

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:138-140`):
Every strongly $\theta$-precontinuous function is strongly $\theta$-$b$-continuous. -/
theorem IsStronglyThetaPrecontinuous.isStronglyThetaBContinuous {f : X → Y}
    (hf : IsStronglyThetaPrecontinuous f) : IsStronglyThetaBContinuous f := by
  rw [isStronglyThetaBContinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isStronglyThetaPrecontinuous_iff.mp hf x V hV hfxV
  exact ⟨U, isBOpen_of_isPreopen hU, hxU, (image_mono (bClosure_subset_preClosure U)).trans hfU⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:140`):
Every strongly $\theta$-precontinuous function is strongly $\theta$-$e$-continuous. -/
theorem IsStronglyThetaPrecontinuous.isStronglyThetaEContinuous {f : X → Y}
    (hf : IsStronglyThetaPrecontinuous f) : IsStronglyThetaEContinuous f := by
  rw [isStronglyThetaEContinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isStronglyThetaPrecontinuous_iff.mp hf x V hV hfxV
  exact ⟨U, isEOpen_of_isPreopen hU, hxU, (image_mono (eClosure_subset_preClosure U)).trans hfU⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:140`):
Every strongly $\theta$-$e$-continuous function is weakly $eR$-continuous. -/
theorem IsStronglyThetaEContinuous.isWeaklyERContinuous {f : X → Y}
    (hf : IsStronglyThetaEContinuous f) : IsWeaklyERContinuous f := by
  rw [isWeaklyERContinuous_iff]
  intro x
  rw [isWeaklyERContinuousAt_iff]
  intro V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isStronglyThetaEContinuous_iff.mp hf x V hV hfxV
  exact ⟨eClosure U, isERegular_eClosure hU, subset_eClosure hxU, hfU.trans subset_closure⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:138`):
Every strongly $\theta$-$b$-continuous function is weakly $BR$-continuous. -/
theorem IsStronglyThetaBContinuous.isWeaklyBRContinuous {f : X → Y}
    (hf : IsStronglyThetaBContinuous f) : IsWeaklyBRContinuous f := by
  rw [isWeaklyBRContinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isStronglyThetaBContinuous_iff.mp hf x V hV hfxV
  exact ⟨bClosure U, isBRegular_bClosure hU, subset_bClosure U hxU, hfU.trans subset_closure⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:136-138`):
Every $BR$-continuous function is weakly $BR$-continuous. -/
theorem IsBRContinuous.isWeaklyBRContinuous {f : X → Y} (hf : IsBRContinuous f) :
    IsWeaklyBRContinuous f := by
  rw [isWeaklyBRContinuous_iff]
  intro x V hV hfxV
  exact ⟨f ⁻¹' V, isBRContinuous_iff.mp hf V hV, hfxV,
    (image_preimage_subset f V).trans subset_closure⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:136-138`):
Every weakly $BR$-continuous function is weakly $b$-continuous. -/
theorem IsWeaklyBRContinuous.isWeaklyBContinuous {f : X → Y} (hf : IsWeaklyBRContinuous f) :
    IsWeaklyBContinuous f := by
  rw [isWeaklyBContinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isWeaklyBRContinuous_iff.mp hf x V hV hfxV
  exact ⟨U, (isBRegular_iff.mp hU).1, hxU, hfU⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:136`):
Every $BR$-continuous function is weakly $b$-continuous. -/
theorem IsBRContinuous.isWeaklyBContinuous {f : X → Y} (hf : IsBRContinuous f) :
    IsWeaklyBContinuous f :=
  hf.isWeaklyBRContinuous.isWeaklyBContinuous

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:138`):
Every weakly clopen function is weakly $BR$-continuous. -/
theorem IsWeaklyClopen.isWeaklyBRContinuous {f : X → Y} (hf : IsWeaklyClopen f) :
    IsWeaklyBRContinuous f := by
  rw [isWeaklyBRContinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isWeaklyClopen_iff.mp hf x V hV hfxV
  exact ⟨U, IsClopen.isBRegular hU, hxU, hfU⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:136-138`):
Every weakly clopen function is weakly $b$-continuous. -/
theorem IsWeaklyClopen.isWeaklyBContinuous {f : X → Y} (hf : IsWeaklyClopen f) :
    IsWeaklyBContinuous f :=
  hf.isWeaklyBRContinuous.isWeaklyBContinuous

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:138-140`):
Every weakly clopen function is weakly $eR$-continuous. -/
theorem IsWeaklyClopen.isWeaklyERContinuous {f : X → Y} (hf : IsWeaklyClopen f) :
    IsWeaklyERContinuous f := by
  rw [isWeaklyERContinuous_iff]
  intro x
  rw [isWeaklyERContinuousAt_iff]
  intro V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isWeaklyClopen_iff.mp hf x V hV hfxV
  exact ⟨U, IsClopen.isERegular hU, hxU, hfU⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:140`):
Every weakly $eR$-continuous function is weakly $e$-continuous. -/
theorem IsWeaklyERContinuous.isWeaklyEContinuous {f : X → Y} (hf : IsWeaklyERContinuous f) :
    IsWeaklyEContinuous f := by
  rw [isWeaklyEContinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf x)
    V hV hfxV
  exact ⟨U, hU.isEOpen, hxU, hfU⟩

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:138-140`):
Every weakly clopen function is weakly $e$-continuous. -/
theorem IsWeaklyClopen.isWeaklyEContinuous {f : X → Y} (hf : IsWeaklyClopen f) :
    IsWeaklyEContinuous f :=
  hf.isWeaklyERContinuous.isWeaklyEContinuous

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:140-142`):
Every $eR$-continuous function is weakly $e$-continuous. -/
theorem IsERContinuous.isWeaklyEContinuous {f : X → Y} (hf : IsERContinuous f) :
    IsWeaklyEContinuous f :=
  hf.isWeaklyERContinuous.isWeaklyEContinuous

/-- **Remark 3.1** (`\label{q}`, `sample-BSPM.tex:140-142`):
Every $e$-continuous function is weakly $e$-continuous. -/
theorem IsEContinuous.isWeaklyEContinuous {f : X → Y} (hf : IsEContinuous f) :
    IsWeaklyEContinuous f := by
  rw [isWeaklyEContinuous_iff]
  intro x V hV hfxV
  exact ⟨f ⁻¹' V, isEContinuous_iff.mp hf V hV, hfxV,
    (image_preimage_subset f V).trans subset_closure⟩

/-! ### Theorem 3.3 (`\label{3}`, `sample-BSPM.tex:162-343`) -/

/-- **Theorem 3.3 $(1) \Rightarrow (2)$** (`\label{3}`, `sample-BSPM.tex:179-198`):
If $f$ is weakly $eR$-continuous, then for all $x \in X$ and open $V \ni f(x)$, there exists an
$e$-$\theta$-open set $U$ containing $x$ such that $f[U] \subseteq \mathrm{cl}(V)$. -/
theorem isWeaklyERContinuous_imp_exists_isEThetaOpen {f : X → Y} (hf : IsWeaklyERContinuous f) :
    ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsEThetaOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V := by
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hfU⟩ := isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf x)
    V hV hfxV
  exact ⟨U, hU.isEThetaOpen, hxU, hfU⟩

/-- **Theorem 3.3 $(2) \Rightarrow (3)$** (`\label{3}`, `sample-BSPM.tex:201-222`):
If for every $x \in X$ and open $V \ni f(x)$ there exists an $e$-$\theta$-open $U \ni x$ with
$f[U] \subseteq \mathrm{cl}(V)$, then $e\text{-}\mathrm{cl}_\theta(f^{-1}[G]) \subseteq
f^{-1}[\mathrm{cl}(G)]$ for every preopen set $G \subseteq Y$. -/
theorem forall_isPreopen_eThetaClosure_preimage_subset_of_exists_isEThetaOpen {f : X → Y}
    (h : ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsEThetaOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V) :
    ∀ G : Set Y, IsPreopen G → eThetaClosure (f ⁻¹' G) ⊆ f ⁻¹' closure G := by
  intro G hG x hx
  by_contra hxcl
  have hfxV : f x ∈ (closure G)ᶜ := hxcl
  obtain ⟨U, hU, hxU, hfU⟩ := h x (closure G)ᶜ isClosed_closure.isOpen_compl hfxV
  obtain ⟨W, hW, hxW, hWU⟩ := isEThetaOpen_iff_forall_exists_isERegular.mp hU x hxU
  obtain ⟨z, hzG, hzW⟩ := mem_eThetaClosure_iff_forall_isERegular.mp hx W hW hxW
  have hfz_cl : f z ∈ closure (closure G)ᶜ := hfU ⟨z, hWU hzW, rfl⟩
  rw [closure_compl] at hfz_cl
  exact hfz_cl (isPreopen_iff.mp hG hzG)

/-- **Theorem 3.3 $(3) \Rightarrow (4)$** (`\label{3}`, `sample-BSPM.tex:224-236`):
If $e\text{-}\mathrm{cl}_\theta(f^{-1}[G]) \subseteq f^{-1}[\mathrm{cl}(G)]$ for all preopen
$G \subseteq Y$, then $f^{-1}[G] \subseteq e\text{-}\mathrm{int}_\theta(f^{-1}[\mathrm{cl}(G)])$
for all preopen $G \subseteq Y$. -/
theorem forall_isPreopen_preimage_subset_eThetaInterior_of_eThetaClosure_subset {f : X → Y}
    (h : ∀ G : Set Y, IsPreopen G → eThetaClosure (f ⁻¹' G) ⊆ f ⁻¹' closure G) :
    ∀ G : Set Y, IsPreopen G → f ⁻¹' G ⊆ eThetaInterior (f ⁻¹' closure G) := by
  intro G hG
  have hGc : IsPreopen (closure G)ᶜ := isClosed_closure.isOpen_compl.isPreopen
  have hsub := h (closure G)ᶜ hGc
  rw [preimage_compl, eThetaClosure_compl, closure_compl, preimage_compl,
    compl_subset_compl] at hsub
  exact (preimage_mono (isPreopen_iff.mp hG)).trans hsub

/-- **Theorem 3.3 $(4) \Rightarrow (5)$** (`\label{3}`, `sample-BSPM.tex:238-250`):
If $f^{-1}[G] \subseteq e\text{-}\mathrm{int}_\theta(f^{-1}[\mathrm{cl}(G)])$ for all preopen
$G \subseteq Y$, then
$e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{int}(\mathrm{cl}(B))]) \subseteq f^{-1}[\mathrm{cl}(B)]$
for all $B \subseteq Y$. -/
theorem forall_eThetaClosure_preimage_interior_closure_subset_of_isPreopen_subset {f : X → Y}
    (h : ∀ G : Set Y, IsPreopen G → f ⁻¹' G ⊆ eThetaInterior (f ⁻¹' closure G)) :
    ∀ B : Set Y, eThetaClosure (f ⁻¹' interior (closure B)) ⊆ f ⁻¹' closure B := by
  intro B
  have hBc : IsPreopen (closure B)ᶜ := isClosed_closure.isOpen_compl.isPreopen
  have hsub := h (closure B)ᶜ hBc
  rwa [preimage_compl, closure_compl, preimage_compl, eThetaInterior_compl,
    compl_subset_compl] at hsub

/-- **Theorem 3.3 $(5) \Rightarrow (6)$** (`\label{3}`, `sample-BSPM.tex:252-261`):
If $e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{int}(\mathrm{cl}(B))]) \subseteq
f^{-1}[\mathrm{cl}(B)]$ for all $B \subseteq Y$, then
$e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{int}(F)]) \subseteq f^{-1}[F]$ for every regular closed
set $F \subseteq Y$. -/
theorem forall_isRegularClosed_eThetaClosure_preimage_interior_subset {f : X → Y}
    (h : ∀ B : Set Y, eThetaClosure (f ⁻¹' interior (closure B)) ⊆ f ⁻¹' closure B) :
    ∀ F : Set Y, IsRegularClosed F → eThetaClosure (f ⁻¹' interior F) ⊆ f ⁻¹' F := by
  intro F hF
  have hsub := h (interior F)
  rwa [isRegularClosed_iff.mp hF] at hsub

/-- **Theorem 3.3 $(6) \Rightarrow (7)$** (`\label{3}`, `sample-BSPM.tex:263-269`):
If $e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{int}(F)]) \subseteq f^{-1}[F]$ for every regular
closed $F \subseteq Y$, then $e\text{-}\mathrm{cl}_\theta(f^{-1}[U]) \subseteq
f^{-1}[\mathrm{cl}(U)]$ for every open $U \subseteq Y$. -/
theorem forall_isOpen_eThetaClosure_preimage_subset_of_isRegularClosed {f : X → Y}
    (h : ∀ F : Set Y, IsRegularClosed F → eThetaClosure (f ⁻¹' interior F) ⊆ f ⁻¹' F) :
    ∀ U : Set Y, IsOpen U → eThetaClosure (f ⁻¹' U) ⊆ f ⁻¹' closure U := by
  intro U hU
  have hsub : f ⁻¹' U ⊆ f ⁻¹' interior (closure U) :=
    preimage_mono (interior_maximal subset_closure hU)
  exact (eThetaClosure_mono hsub).trans (h (closure U) (isRegularClosed_closure_of_isOpen hU))

/-- **Theorem 3.3 $(7) \Rightarrow (8)$** (`\label{3}`, `sample-BSPM.tex:271-283`):
If $e\text{-}\mathrm{cl}_\theta(f^{-1}[U]) \subseteq f^{-1}[\mathrm{cl}(U)]$ for every open
$U \subseteq Y$, then $f^{-1}[U] \subseteq e\text{-}\mathrm{int}_\theta(f^{-1}[\mathrm{cl}(U)])$
for every open $U \subseteq Y$. -/
theorem forall_isOpen_preimage_subset_eThetaInterior_of_eThetaClosure_subset {f : X → Y}
    (h : ∀ U : Set Y, IsOpen U → eThetaClosure (f ⁻¹' U) ⊆ f ⁻¹' closure U) :
    ∀ U : Set Y, IsOpen U → f ⁻¹' U ⊆ eThetaInterior (f ⁻¹' closure U) := by
  intro U hU
  have hsub := h (closure U)ᶜ isClosed_closure.isOpen_compl
  rw [preimage_compl, eThetaClosure_compl, closure_compl, preimage_compl,
    compl_subset_compl] at hsub
  exact (preimage_mono (interior_maximal subset_closure hU)).trans hsub

/-- **Theorem 3.3 $(8) \Rightarrow (9)$** (`\label{3}`, `sample-BSPM.tex:285-300`):
If $f^{-1}[U] \subseteq e\text{-}\mathrm{int}_\theta(f^{-1}[\mathrm{cl}(U)])$ for every open
$U \subseteq Y$, then $f[e\text{-}\mathrm{cl}_\theta(A)] \subseteq \mathrm{cl}_\theta(f[A])$ for
every subset $A \subseteq X$. -/
theorem forall_image_eThetaClosure_subset_thetaClosure_of_isOpen_preimage_subset {f : X → Y}
    (h : ∀ U : Set Y, IsOpen U → f ⁻¹' U ⊆ eThetaInterior (f ⁻¹' closure U)) :
    ∀ A : Set X, f '' eThetaClosure A ⊆ thetaClosure (f '' A) := by
  rintro A _ ⟨x, hx, rfl⟩
  rw [mem_thetaClosure_iff]
  intro V hV hfxV
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hA_sub : A ⊆ f ⁻¹' (closure V)ᶜ := by
    intro a ha hfa
    have hEmpty : f a ∈ (∅ : Set Y) := hne ▸ ⟨hfa, ⟨a, ha, rfl⟩⟩
    exact hEmpty
  have hx_int : x ∈ eThetaInterior (f ⁻¹' closure V) := h V hV hfxV
  have hx_cl : x ∈ eThetaClosure (f ⁻¹' (closure V)ᶜ) := eThetaClosure_mono hA_sub hx
  rw [preimage_compl, eThetaClosure_compl] at hx_cl
  exact hx_cl hx_int

/-- **Theorem 3.3 $(9) \Rightarrow (10)$** (`\label{3}`, `sample-BSPM.tex:302-311`):
If $f[e\text{-}\mathrm{cl}_\theta(A)] \subseteq \mathrm{cl}_\theta(f[A])$ for all $A \subseteq X$,
then $e\text{-}\mathrm{cl}_\theta(f^{-1}[B]) \subseteq f^{-1}[\mathrm{cl}_\theta(B)]$ for all
$B \subseteq Y$. -/
theorem forall_eThetaClosure_preimage_subset_preimage_thetaClosure_of_image_subset {f : X → Y}
    (h : ∀ A : Set X, f '' eThetaClosure A ⊆ thetaClosure (f '' A)) :
    ∀ B : Set Y, eThetaClosure (f ⁻¹' B) ⊆ f ⁻¹' thetaClosure B := by
  intro B
  rw [← image_subset_iff]
  exact (h (f ⁻¹' B)).trans (thetaClosure_mono (image_preimage_subset f B))

/-- **Theorem 3.3 $(10) \Rightarrow (11)$** (`\label{3}`, `sample-BSPM.tex:313-319`):
If $e\text{-}\mathrm{cl}_\theta(f^{-1}[B]) \subseteq f^{-1}[\mathrm{cl}_\theta(B)]$ for all
$B \subseteq Y$, then
$e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{int}(\mathrm{cl}_\theta(B))]) \subseteq
f^{-1}[\mathrm{cl}_\theta(B)]$ for all $B \subseteq Y$. -/
theorem forall_eThetaClosure_preimage_interior_thetaClosure_subset {f : X → Y}
    (h : ∀ B : Set Y, eThetaClosure (f ⁻¹' B) ⊆ f ⁻¹' thetaClosure B) :
    ∀ B : Set Y, eThetaClosure (f ⁻¹' interior (thetaClosure B)) ⊆ f ⁻¹' thetaClosure B := by
  intro B
  refine (h (interior (thetaClosure B))).trans (preimage_mono ?_)
  rw [← IsOpen.closure_eq_thetaClosure isOpen_interior]
  exact closure_minimal interior_subset (isClosed_thetaClosure B)

/-- **Theorem 3.3 $(11) \Rightarrow (1)$** (`\label{3}`, `sample-BSPM.tex:321-343`):
If $e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{int}(\mathrm{cl}_\theta(B))]) \subseteq
f^{-1}[\mathrm{cl}_\theta(B)]$ for all $B \subseteq Y$, then $f$ is weakly $eR$-continuous. -/
theorem isWeaklyERContinuous_of_forall_eThetaClosure_preimage_interior_thetaClosure_subset
    {f : X → Y}
    (h : ∀ B : Set Y, eThetaClosure (f ⁻¹' interior (thetaClosure B)) ⊆ f ⁻¹' thetaClosure B) :
    IsWeaklyERContinuous f := by
  have h7 : ∀ U : Set Y, IsOpen U → eThetaClosure (f ⁻¹' U) ⊆ f ⁻¹' closure U := by
    intro U hU
    have hU_sub : U ⊆ interior (thetaClosure U) := by
      rw [← IsOpen.closure_eq_thetaClosure hU]
      exact interior_maximal subset_closure hU
    have hsub := (eThetaClosure_mono (preimage_mono hU_sub)).trans (h U)
    rwa [← IsOpen.closure_eq_thetaClosure hU] at hsub
  have h8 := forall_isOpen_preimage_subset_eThetaInterior_of_eThetaClosure_subset h7
  rw [isWeaklyERContinuous_iff]
  intro x
  rw [isWeaklyERContinuousAt_iff]
  intro V hV hfxV
  obtain ⟨U, hU, hxU, hUV⟩ := mem_eThetaInterior_iff_exists_isERegular.mp (h8 V hV hfxV)
  exact ⟨U, hU, hxU, image_subset_iff.mpr hUV⟩

/-- **Theorem 3.3** (`\label{3}`, `sample-BSPM.tex:162-175`):
All 11 characterizations of a weakly $eR$-continuous function $f : X \to Y$ are equivalent. -/
theorem isWeaklyERContinuous_tfae (f : X → Y) :
    List.TFAE
      [ IsWeaklyERContinuous f,
        ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
          ∃ U : Set X, IsEThetaOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V,
        ∀ U : Set Y, IsPreopen U → eThetaClosure (f ⁻¹' U) ⊆ f ⁻¹' closure U,
        ∀ U : Set Y, IsPreopen U → f ⁻¹' U ⊆ eThetaInterior (f ⁻¹' closure U),
        ∀ B : Set Y, eThetaClosure (f ⁻¹' interior (closure B)) ⊆ f ⁻¹' closure B,
        ∀ F : Set Y, IsRegularClosed F → eThetaClosure (f ⁻¹' interior F) ⊆ f ⁻¹' F,
        ∀ U : Set Y, IsOpen U → eThetaClosure (f ⁻¹' U) ⊆ f ⁻¹' closure U,
        ∀ U : Set Y, IsOpen U → f ⁻¹' U ⊆ eThetaInterior (f ⁻¹' closure U),
        ∀ A : Set X, f '' eThetaClosure A ⊆ thetaClosure (f '' A),
        ∀ B : Set Y, eThetaClosure (f ⁻¹' B) ⊆ f ⁻¹' thetaClosure B,
        ∀ B : Set Y, eThetaClosure (f ⁻¹' interior (thetaClosure B)) ⊆ f ⁻¹' thetaClosure B ] := by
  tfae_have 1 → 2 := isWeaklyERContinuous_imp_exists_isEThetaOpen
  tfae_have 2 → 3 := forall_isPreopen_eThetaClosure_preimage_subset_of_exists_isEThetaOpen
  tfae_have 3 → 4 := forall_isPreopen_preimage_subset_eThetaInterior_of_eThetaClosure_subset
  tfae_have 4 → 5 := forall_eThetaClosure_preimage_interior_closure_subset_of_isPreopen_subset
  tfae_have 5 → 6 := forall_isRegularClosed_eThetaClosure_preimage_interior_subset
  tfae_have 6 → 7 := forall_isOpen_eThetaClosure_preimage_subset_of_isRegularClosed
  tfae_have 7 → 8 := forall_isOpen_preimage_subset_eThetaInterior_of_eThetaClosure_subset
  tfae_have 8 → 9 := forall_image_eThetaClosure_subset_thetaClosure_of_isOpen_preimage_subset
  tfae_have 9 → 10 := forall_eThetaClosure_preimage_subset_preimage_thetaClosure_of_image_subset
  tfae_have 10 → 11 := forall_eThetaClosure_preimage_interior_thetaClosure_subset
  tfae_have 11 → 1 :=
    isWeaklyERContinuous_of_forall_eThetaClosure_preimage_interior_thetaClosure_subset
  tfae_finish

/-- **Theorem 3.3 $(1) \Leftrightarrow (2)$** (`\label{3}`, `sample-BSPM.tex:164-165`):
$f$ is weakly $eR$-continuous iff for all $x \in X$ and open $V \ni f(x)$, there exists an
$e$-$\theta$-open set $U \ni x$ such that $f[U] \subseteq \mathrm{cl}(V)$. -/
theorem isWeaklyERContinuous_iff_forall_exists_isEThetaOpen {f : X → Y} :
    IsWeaklyERContinuous f ↔
      ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
        ∃ U : Set X, IsEThetaOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V :=
  (isWeaklyERContinuous_tfae f).out 1 2

/-- **Theorem 3.3 $(1) \Leftrightarrow (3)$** (`\label{3}`, `sample-BSPM.tex:164,166`):
$f$ is weakly $eR$-continuous iff $e\text{-}\mathrm{cl}_\theta(f^{-1}[U]) \subseteq
f^{-1}[\mathrm{cl}(U)]$ for every preopen set $U \subseteq Y$. -/
theorem isWeaklyERContinuous_iff_forall_isPreopen_eThetaClosure_preimage_subset {f : X → Y} :
    IsWeaklyERContinuous f ↔
      ∀ U : Set Y, IsPreopen U → eThetaClosure (f ⁻¹' U) ⊆ f ⁻¹' closure U :=
  (isWeaklyERContinuous_tfae f).out 1 3

/-- **Theorem 3.3 $(1) \Leftrightarrow (4)$** (`\label{3}`, `sample-BSPM.tex:164,167`):
$f$ is weakly $eR$-continuous iff $f^{-1}[U] \subseteq
e\text{-}\mathrm{int}_\theta(f^{-1}[\mathrm{cl}(U)])$ for every preopen set $U \subseteq Y$. -/
theorem isWeaklyERContinuous_iff_forall_isPreopen_preimage_subset_eThetaInterior {f : X → Y} :
    IsWeaklyERContinuous f ↔
      ∀ U : Set Y, IsPreopen U → f ⁻¹' U ⊆ eThetaInterior (f ⁻¹' closure U) :=
  (isWeaklyERContinuous_tfae f).out 1 4

/-- **Theorem 3.3 $(1) \Leftrightarrow (5)$** (`\label{3}`, `sample-BSPM.tex:164,168`):
$f$ is weakly $eR$-continuous iff
$e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{int}(\mathrm{cl}(B))]) \subseteq
f^{-1}[\mathrm{cl}(B)]$ for every subset $B \subseteq Y$. -/
theorem isWeaklyERContinuous_iff_forall_eThetaClosure_preimage_interior_closure_subset
    {f : X → Y} :
    IsWeaklyERContinuous f ↔
      ∀ B : Set Y, eThetaClosure (f ⁻¹' interior (closure B)) ⊆ f ⁻¹' closure B :=
  (isWeaklyERContinuous_tfae f).out 1 5

/-- **Theorem 3.3 $(1) \Leftrightarrow (6)$** (`\label{3}`, `sample-BSPM.tex:164,169`):
$f$ is weakly $eR$-continuous iff
$e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{int}(F)]) \subseteq f^{-1}[F]$ for every regular closed
set $F \subseteq Y$. -/
theorem isWeaklyERContinuous_iff_forall_isRegularClosed_eThetaClosure_preimage_interior_subset
    {f : X → Y} :
    IsWeaklyERContinuous f ↔
      ∀ F : Set Y, IsRegularClosed F → eThetaClosure (f ⁻¹' interior F) ⊆ f ⁻¹' F :=
  (isWeaklyERContinuous_tfae f).out 1 6

/-- **Theorem 3.3 $(1) \Leftrightarrow (7)$** (`\label{3}`, `sample-BSPM.tex:164,170`):
$f$ is weakly $eR$-continuous iff $e\text{-}\mathrm{cl}_\theta(f^{-1}[U]) \subseteq
f^{-1}[\mathrm{cl}(U)]$ for every open subset $U \subseteq Y$. -/
theorem isWeaklyERContinuous_iff_forall_isOpen_eThetaClosure_preimage_subset {f : X → Y} :
    IsWeaklyERContinuous f ↔ ∀ U : Set Y, IsOpen U → eThetaClosure (f ⁻¹' U) ⊆ f ⁻¹' closure U :=
  (isWeaklyERContinuous_tfae f).out 1 7

/-- **Theorem 3.3 $(1) \Leftrightarrow (8)$** (`\label{3}`, `sample-BSPM.tex:164,171`):
$f$ is weakly $eR$-continuous iff $f^{-1}[U] \subseteq
e\text{-}\mathrm{int}_\theta(f^{-1}[\mathrm{cl}(U)])$ for every open subset $U \subseteq Y$. -/
theorem isWeaklyERContinuous_iff_forall_isOpen_preimage_subset_eThetaInterior {f : X → Y} :
    IsWeaklyERContinuous f ↔ ∀ U : Set Y, IsOpen U → f ⁻¹' U ⊆ eThetaInterior (f ⁻¹' closure U) :=
  (isWeaklyERContinuous_tfae f).out 1 8

/-- **Theorem 3.3 $(1) \Leftrightarrow (9)$** (`\label{3}`, `sample-BSPM.tex:164,172`):
$f$ is weakly $eR$-continuous iff $f[e\text{-}\mathrm{cl}_\theta(A)] \subseteq
\mathrm{cl}_\theta(f[A])$ for every subset $A \subseteq X$. -/
theorem isWeaklyERContinuous_iff_forall_image_eThetaClosure_subset_thetaClosure {f : X → Y} :
    IsWeaklyERContinuous f ↔ ∀ A : Set X, f '' eThetaClosure A ⊆ thetaClosure (f '' A) :=
  (isWeaklyERContinuous_tfae f).out 1 9

/-- **Theorem 3.3 $(1) \Leftrightarrow (10)$** (`\label{3}`, `sample-BSPM.tex:164,173`):
$f$ is weakly $eR$-continuous iff $e\text{-}\mathrm{cl}_\theta(f^{-1}[B]) \subseteq
f^{-1}[\mathrm{cl}_\theta(B)]$ for every subset $B \subseteq Y$. -/
theorem isWeaklyERContinuous_iff_forall_eThetaClosure_preimage_subset_thetaClosure {f : X → Y} :
    IsWeaklyERContinuous f ↔ ∀ B : Set Y, eThetaClosure (f ⁻¹' B) ⊆ f ⁻¹' thetaClosure B :=
  (isWeaklyERContinuous_tfae f).out 1 10

/-- **Theorem 3.3 $(1) \Leftrightarrow (11)$** (`\label{3}`, `sample-BSPM.tex:164,174`):
$f$ is weakly $eR$-continuous iff
$e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{int}(\mathrm{cl}_\theta(B))]) \subseteq
f^{-1}[\mathrm{cl}_\theta(B)]$ for every subset $B \subseteq Y$. -/
theorem isWeaklyERContinuous_iff_forall_eThetaClosure_preimage_interior_thetaClosure_subset
    {f : X → Y} :
    IsWeaklyERContinuous f ↔
      ∀ B : Set Y, eThetaClosure (f ⁻¹' interior (thetaClosure B)) ⊆ f ⁻¹' thetaClosure B :=
  (isWeaklyERContinuous_tfae f).out 1 11

/-! ### Theorems 3.4, 3.5, 3.6, 3.7, 3.8, 3.9, and 3.10 (`sample-BSPM.tex:349-479`) -/

/-- **Theorem 3.4** (`sample-BSPM.tex:349-351`):
If $f : X \to Y$ is contra $e\theta$-continuous, then $f$ is weakly $eR$-continuous. -/
theorem IsContraEThetaContinuous.isWeaklyERContinuous {f : X → Y}
    (hf : IsContraEThetaContinuous f) : IsWeaklyERContinuous f := by
  rw [isWeaklyERContinuous_iff_forall_isOpen_eThetaClosure_preimage_subset]
  intro V hV
  rw [(isContraEThetaContinuous_iff.mp hf V hV).eThetaClosure_eq]
  exact preimage_mono subset_closure

/-- **Theorem 3.5** (`\label{4}`, `sample-BSPM.tex:364-368`):
A function $f : X \to Y$ is weakly $eR$-continuous at $x \in X$ if and only if
$x \in e\text{-}\mathrm{int}_\theta(f^{-1}[\mathrm{cl}(V)])$ for each open neighborhood $V$ of
$f(x)$. -/
theorem isWeaklyERContinuousAt_iff_mem_eThetaInterior {f : X → Y} {x : X} :
    IsWeaklyERContinuousAt f x ↔
      ∀ V : Set Y, IsOpen V → f x ∈ V → x ∈ eThetaInterior (f ⁻¹' closure V) := by
  rw [isWeaklyERContinuousAt_iff]
  refine forall₃_congr fun V _ _ ↦ ?_
  rw [mem_eThetaInterior_iff_exists_isERegular]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ image_subset_iff

/-- Filter-neighborhood formulation of **Theorem 3.5** (`\label{4}`, `sample-BSPM.tex:364-368`):
$f$ is weakly $eR$-continuous at $x \in X$ if and only if
$x \in e\text{-}\mathrm{int}_\theta(f^{-1}[\mathrm{cl}(V)])$ for every neighborhood
$V \in \mathcal{N}(f(x))$. -/
theorem isWeaklyERContinuousAt_iff_mem_eThetaInterior_nhds {f : X → Y} {x : X} :
    IsWeaklyERContinuousAt f x ↔
      ∀ V ∈ nhds (f x), x ∈ eThetaInterior (f ⁻¹' closure V) := by
  rw [isWeaklyERContinuousAt_iff_mem_eThetaInterior]
  constructor
  · intro h V hV
    obtain ⟨W, hWV, hW, hfxW⟩ := mem_nhds_iff.mp hV
    exact eThetaInterior_mono (preimage_mono (closure_mono hWV)) (h W hW hfxW)
  · intro h V hV hfxV
    exact h V (hV.mem_nhds hfxV)

/-- **Theorem 3.6** (`sample-BSPM.tex:400-402`):
If $f : X \to Y$ is weakly $eR$-continuous at $x \in X$, then for every open neighborhood $V$ of
$f(x)$ and every $a$-open neighborhood $H$ of $x$, there exists a nonempty $e$-open set
$U \subseteq H$ such that $U \subseteq e\text{-}\mathrm{cl}_\theta(f^{-1}[\mathrm{cl}(V)])$. -/
theorem IsWeaklyERContinuousAt.exists_isEOpen_subset_eThetaClosure {f : X → Y} {x : X}
    (hf : IsWeaklyERContinuousAt f x) {V : Set Y} (hV : IsOpen V) (hfxV : f x ∈ V)
    {H : Set X} (hH : IsAOpen H) (hxH : x ∈ H) :
    ∃ U : Set X, U.Nonempty ∧ IsEOpen U ∧ U ⊆ H ∧ U ⊆ eThetaClosure (f ⁻¹' closure V) := by
  have hx_int : x ∈ eThetaInterior (f ⁻¹' closure V) :=
    isWeaklyERContinuousAt_iff_mem_eThetaInterior.mp hf V hV hfxV
  obtain ⟨G, hG, hxG, hG_sub⟩ :=
    isEThetaOpen_iff_forall_exists_isERegular.mp
      (isEThetaOpen_eThetaInterior (f ⁻¹' closure V)) x hx_int
  refine ⟨H ∩ G, ⟨x, hxH, hxG⟩, isEOpen_inter_of_isAOpen_isEOpen hH hG.isEOpen, inter_subset_left,
    ?_⟩
  exact inter_subset_right.trans
    (hG_sub.trans ((eThetaInterior_subset _).trans (subset_eThetaClosure _)))

/-- **Theorem 3.7** (`sample-BSPM.tex:423-425`):
Let $f : X \to Y$ be a function. If $f^{-1}[\mathrm{cl}_\theta(U)]$ is $e$-$\theta$-closed in $X$
for every subset $U$ of $Y$, then $f$ is weakly $eR$-continuous. -/
theorem isWeaklyERContinuous_of_forall_isEThetaClosed_preimage_thetaClosure {f : X → Y}
    (h : ∀ U : Set Y, IsEThetaClosed (f ⁻¹' thetaClosure U)) :
    IsWeaklyERContinuous f := by
  rw [isWeaklyERContinuous_iff_forall_eThetaClosure_preimage_subset_thetaClosure]
  intro U
  calc
    eThetaClosure (f ⁻¹' U) ⊆ eThetaClosure (f ⁻¹' thetaClosure U) :=
      eThetaClosure_mono (preimage_mono (subset_thetaClosure U))
    _ = f ⁻¹' thetaClosure U := (h U).eThetaClosure_eq

/-- **Theorem 3.8(2)** (`\label{b}`, `sample-BSPM.tex:435-439`):
If $f : X \to Y$ is weakly $eR$-continuous, then $f^{-1}[V]$ is $e$-$\theta$-closed in $X$ for each
$\theta$-closed set $V$ of $Y$. -/
theorem IsWeaklyERContinuous.isEThetaClosed_preimage_of_isThetaClosed {f : X → Y}
    (hf : IsWeaklyERContinuous f) {V : Set Y} (hV : IsThetaClosed V) :
    IsEThetaClosed (f ⁻¹' V) := by
  rw [isEThetaClosed_iff_subset]
  have h10 := isWeaklyERContinuous_iff_forall_eThetaClosure_preimage_subset_thetaClosure.mp hf V
  rwa [isThetaClosed_iff_thetaClosure_eq.mp hV] at h10

/-- **Theorem 3.8(1)** (`\label{b}`, `sample-BSPM.tex:435-439`):
If $f : X \to Y$ is weakly $eR$-continuous, then $f^{-1}[U]$ is $e$-$\theta$-open in $X$ for each
$\theta$-open set $U$ of $Y$. -/
theorem IsWeaklyERContinuous.isEThetaOpen_preimage_of_isThetaOpen {f : X → Y}
    (hf : IsWeaklyERContinuous f) {U : Set Y} (hU : IsThetaOpen U) :
    IsEThetaOpen (f ⁻¹' U) := by
  rw [isEThetaOpen_iff, ← preimage_compl]
  have hUc : IsThetaClosed Uᶜ := by rwa [isThetaClosed_iff, compl_compl]
  exact hf.isEThetaClosed_preimage_of_isThetaClosed hUc

/-- Combined statement of **Theorem 3.8** (`\label{b}`, `sample-BSPM.tex:435-439`). -/
theorem IsWeaklyERContinuous.isEThetaOpen_and_isEThetaClosed_preimage {f : X → Y}
    (hf : IsWeaklyERContinuous f) :
    (∀ U : Set Y, IsThetaOpen U → IsEThetaOpen (f ⁻¹' U)) ∧
      (∀ V : Set Y, IsThetaClosed V → IsEThetaClosed (f ⁻¹' V)) :=
  ⟨fun _ hU ↦ hf.isEThetaOpen_preimage_of_isThetaOpen hU,
    fun _ hV ↦ hf.isEThetaClosed_preimage_of_isThetaClosed hV⟩

/-- **Theorem 3.9** (`\label{6}`, `sample-BSPM.tex:445-447`):
A function $f : X \to Y$ is strongly $\theta$-$e$-continuous if and only if for all $x \in X$ and
every open set $V$ of $Y$ containing $f(x)$, there exists $U \in eR(X, x)$ such that
$f[U] \subseteq V$. -/
theorem isStronglyThetaEContinuous_iff_forall_exists_isERegular {f : X → Y} :
    IsStronglyThetaEContinuous f ↔
      ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
        ∃ U : Set X, IsERegular U ∧ x ∈ U ∧ f '' U ⊆ V := by
  rw [isStronglyThetaEContinuous_iff]
  constructor
  · intro hf x V hV hfxV
    obtain ⟨U, hU, hxU, hfU⟩ := hf x V hV hfxV
    exact ⟨eClosure U, isERegular_eClosure hU, subset_eClosure hxU, hfU⟩
  · intro hf x V hV hfxV
    obtain ⟨U, hU, hxU, hfU⟩ := hf x V hV hfxV
    exact ⟨U, hU.isEOpen, hxU, hU.eClosure_eq.symm ▸ hfU⟩

/-- **Theorem 3.10** (`sample-BSPM.tex:449-453`):
Let $f : X \to Y$ be a function. If $Y$ is a regular space, then $f$ is weakly $eR$-continuous if
and only if $f$ is strongly $\theta$-$e$-continuous. -/
theorem isWeaklyERContinuous_iff_isStronglyThetaEContinuous [RegularSpace Y] {f : X → Y} :
    IsWeaklyERContinuous f ↔ IsStronglyThetaEContinuous f := by
  constructor
  · intro hf
    rw [isStronglyThetaEContinuous_iff_forall_exists_isERegular]
    intro x V hV hfxV
    obtain ⟨F, hF_nhds, hF_closed, hFV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hfxV)
    obtain ⟨H, hHF, hH_open, hfxH⟩ := mem_nhds_iff.mp hF_nhds
    obtain ⟨U, hU, hxU, hfU⟩ :=
      isWeaklyERContinuousAt_iff.mp (isWeaklyERContinuous_iff.mp hf x) H hH_open hfxH
    exact ⟨U, hU, hxU, hfU.trans ((closure_minimal hHF hF_closed).trans hFV)⟩
  · exact IsStronglyThetaEContinuous.isWeaklyERContinuous

end Papers.arxiv_2405_09294
