module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Gruszczyński, Zhiguang Zhao, "Hybrid
   logic for strict betweenness", arXiv:2410.20837 (v1), https://arxiv.org/abs/2410.20837v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20837.Betweenness
public import Papers.arxiv_2410_20837.HybridSyntax
public import Papers.arxiv_2410_20837.GoldblattThomason
public import Papers.arxiv_2410_20837.NonDefinability
public import Papers.arxiv_2410_20837.BhCalculus
public import Papers.arxiv_2410_20837.BhCompleteness

/-!
# Relative Definability of Density and Operator Elimination on `LBWE`

Section 6 of Gruszczyński--Zhao (`arXiv:2410.20837v1`): elimination of $\mathsf{E}$ and $@_i$ over
`LBWE`, modal relative-density characterization $\mathsf{C} p \to \mathsf{C}\mathsf{C} p$ (Figures 2
and 3), and Sahlqvist--van Benthem correspondence with $(\mathtt{HB8'})$ on arbitrary
`betaType`-frames, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Theorem 6.1 (`\label{th:E-elimination-in-LBWE}`, `main.tex:787-794`):
  `satisfies_ex_iff_bmod_top_or_of_isLBWE`, `validOnFrame_ex_iff_bmod_top_or_of_isLBWE`.
- `@_i` and $\mathsf{E}$ elimination (`main.tex:796-800`): `satisfies_at_iff_ex_nom_and`,
  `validOnFrame_at_iff_ex_nom_and`, `satisfies_at_iff_bmod_top_or_of_isLBWE`,
  `validOnFrame_at_iff_bmod_top_or_of_isLBWE`, `PolyFormula.elimAtEx`,
  `isRelativelyHybridAtDefinableOn_lbweFrameClass_iff`,
  `isRelativelyHybridExDefinableOn_lbweFrameClass_iff`,
  `isRelativelyHybridAtExDefinableOn_lbweFrameClass_iff`.
- Theorem 6.2 (`\label{th:relative-density}`, `main.tex:807-898`, Figures 2 and 3):
  `figure2_gap_refutes_conv_conv`, `figure3_refute_conv_conv_witnesses_gap`,
  `isB8_iff_validOnFrame_conv_imp_conv_conv_of_isLBWE`,
  `isB8_iff_bhValidOnFrame_conv_imp_conv_conv_of_isLBWE`,
  `isRelativelyModalDefinableOn_b8FrameClass_lbweFrameClass`.
- Sahlqvist--van Benthem correspondence (`\eqref{HB8'}`, `main.tex:900-918`):
  `sahlqvist_conv_imp_conv_conv_fo_iff`,
  `validOnFrame_conv_imp_conv_conv_iff_validInModel_bmod_nom_imp_conv_conv`,
  `validOnFrame_conv_imp_conv_conv_iff_axHB8'_of_ne`, `validOnFrame_conv_imp_conv_conv_iff_axHB8'`,
  `isB8_iff_validOnFrame_axHB8'_of_isLBWE`,
  `isRelativelyPureBasicHybridDefinableOn_b8FrameClass_lbweFrameClass`,
  `not_direct_density_conv_imp_conv_conv_and_axHB8'`,
  `integer_and_rational_relative_density_witnesses`.

## Formalization Notes

None in Section 6; `$u_1 = w_2 \text{ and } u_1 = w_2$` at `main.tex:823` is handled via `(B1)` and
`(B2)`.
-/

public section

namespace Papers.arxiv_2410_20837

universe u v v' w

section InternalHelpers

private theorem satisfies_bmod_toBetweenness {P : Type v} {Ω : Type v'}
    {M : Model.{0, v, v', w} betaType P Ω} {w : M.frame.World} {φ ψ : PolyFormula betaType P Ω} :
    PolyFormula.Satisfies M w (.bmod φ ψ) ↔ ∃ x y : M.frame.World, M.frame.toBetweenness x w y ∧
      PolyFormula.Satisfies M x φ ∧ PolyFormula.Satisfies M y ψ := by
  rw [PolyFormula.satisfies_bmod]
  have hfun (x y : M.frame.World) : (fun j : Fin 2 ↦ if j = 0 then x else y) = ![x, y] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  simp only [hfun]
private theorem satisfies_conv_toBetweenness {P : Type v} {Ω : Type v'}
    {M : Model.{0, v, v', w} betaType P Ω} {w : M.frame.World} {φ : PolyFormula betaType P Ω} :
    PolyFormula.Satisfies M w (.conv φ) ↔ ∃ x y : M.frame.World, M.frame.toBetweenness x w y ∧
      PolyFormula.Satisfies M x φ ∧ PolyFormula.Satisfies M y φ := by
  rw [PolyFormula.conv_def]; exact satisfies_bmod_toBetweenness
private theorem isBasicHybrid_or_iff {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {φ ψ : PolyFormula τ P Ω} :
    (PolyFormula.or φ ψ).IsBasicHybrid ↔ φ.IsBasicHybrid ∧ ψ.IsBasicHybrid := by
  rw [PolyFormula.or_def]; simp
private theorem isBasicHybrid_imp_iff {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {φ ψ : PolyFormula τ P Ω} :
    (PolyFormula.imp φ ψ).IsBasicHybrid ↔ φ.IsBasicHybrid ∧ ψ.IsBasicHybrid := by
  rw [PolyFormula.imp_def]; simp
private theorem isBasicHybrid_bmod_iff {P : Type v} {Ω : Type v'}
    {φ ψ : PolyFormula betaType P Ω} :
    (PolyFormula.bmod φ ψ).IsBasicHybrid ↔ φ.IsBasicHybrid ∧ ψ.IsBasicHybrid := by
  rw [PolyFormula.bmod_def]; simp [Fin.forall_fin_two]
private theorem isBasicHybrid_conv_iff {P : Type v} {Ω : Type v'} {φ : PolyFormula betaType P Ω} :
    (PolyFormula.conv φ).IsBasicHybrid ↔ φ.IsBasicHybrid := by
  rw [PolyFormula.conv_def, isBasicHybrid_bmod_iff, and_self_iff]
private theorem lbwe_ne_left {W : Type*} {B : W → W → W → Prop} (h : IsLBWE B)
    {x y z : W} (hb : B x y z) : x ≠ y := ((pairwiseDistinct_iff x y z).mp (h.distinct hb)).1
private theorem lbwe_ne_ends {W : Type*} {B : W → W → W → Prop} (h : IsLBWE B)
    {x y z : W} (hb : B x y z) : x ≠ z := ((pairwiseDistinct_iff x y z).mp (h.distinct hb)).2.1
private theorem lbwe_ne_right {W : Type*} {B : W → W → W → Prop} (h : IsLBWE B)
    {x y z : W} (hb : B x y z) : y ≠ z := ((pairwiseDistinct_iff x y z).mp (h.distinct hb)).2.2

end InternalHelpers

/-! ### Elimination of `E` and `@` over `LBWE` -/

section OperatorElimination

variable {P : Type v} {Ω : Type v'}

/-- Pointwise elimination of $\mathsf{E}\varphi$ as $\langle B \rangle(\varphi, \top) \vee \varphi$
in any model over an `LBWE` frame. -/
theorem satisfies_ex_iff_bmod_top_or_of_isLBWE (M : Model.{0, v, v', w} betaType P Ω)
    (hLBWE : IsLBWE M.frame.toBetweenness) (w : M.frame.World) (φ : PolyFormula betaType P Ω) :
    PolyFormula.Satisfies M w φ.ex ↔ PolyFormula.Satisfies M w (.or (.bmod φ .top) φ) := by
  rw [PolyFormula.satisfies_ex, PolyFormula.satisfies_or, satisfies_bmod_toBetweenness]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
  · by_cases hwx : w = x
    · subst hwx; exact Or.inr hx
    · obtain ⟨u, hB⟩ := hLBWE.exists_to_one_side_right hwx
      exact Or.inl ⟨x, u, hB, hx, PolyFormula.satisfies_top M u⟩
  · rintro (⟨x, _, _, hx, _⟩ | hw); exacts [⟨x, hx⟩, ⟨w, hw⟩]

/-- Frame validity of $\mathsf{E}\varphi \leftrightarrow \langle B \rangle(\varphi, \top) \vee
\varphi$ on every `LBWE` frame. -/
theorem validOnFrame_ex_iff_bmod_top_or_of_isLBWE {F : Frame.{0, w} betaType}
    (hF : F ∈ lbweFrameClass) (φ : PolyFormula betaType P Ω) :
    ValidOnFrame F (PolyFormula.iff φ.ex (.or (.bmod φ .top) φ)) := by
  rw [validOnFrame_iff]; intro V w; rw [PolyFormula.satisfies_iff]
  exact satisfies_ex_iff_bmod_top_or_of_isLBWE ⟨F, V⟩ (mem_lbweFrameClass_iff.mp hF) w φ

/-- Pointwise equivalence between $@_i \varphi$ and $\mathsf{E}(i \wedge \varphi)$ in any polyadic
hybrid Kripke model. -/
theorem satisfies_at_iff_ex_nom_and {τ : SimilarityType.{u}} (M : Model.{u, v, v', w} τ P Ω)
    (w : M.frame.World) (i : Ω) (φ : PolyFormula τ P Ω) :
    PolyFormula.Satisfies M w (.at i φ) ↔ PolyFormula.Satisfies M w (.ex (.and (.nom i) φ)) := by
  simp only [PolyFormula.satisfies_at, PolyFormula.satisfies_ex, PolyFormula.satisfies_and,
    PolyFormula.satisfies_nom, exists_eq_left]

/-- Frame validity of $@_i \varphi \leftrightarrow \mathsf{E}(i \wedge \varphi)$ on any polyadic
Kripke frame. -/
theorem validOnFrame_at_iff_ex_nom_and {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (i : Ω) (φ : PolyFormula τ P Ω) :
    ValidOnFrame F (PolyFormula.iff (.at i φ) (.ex (.and (.nom i) φ))) := by
  rw [validOnFrame_iff]; intro V w; rw [PolyFormula.satisfies_iff]
  exact satisfies_at_iff_ex_nom_and ⟨F, V⟩ w i φ

/-- Pointwise elimination of $@_i \varphi$ as
$\langle B \rangle(i \wedge \varphi, \top) \vee (i \wedge \varphi)$ over an `LBWE` frame. -/
theorem satisfies_at_iff_bmod_top_or_of_isLBWE (M : Model.{0, v, v', w} betaType P Ω)
    (hLBWE : IsLBWE M.frame.toBetweenness) (w : M.frame.World) (i : Ω)
    (φ : PolyFormula betaType P Ω) :
    PolyFormula.Satisfies M w (.at i φ) ↔
      PolyFormula.Satisfies M w (.or (.bmod (.and (.nom i) φ) .top) (.and (.nom i) φ)) :=
  (satisfies_at_iff_ex_nom_and M w i φ).trans
    (satisfies_ex_iff_bmod_top_or_of_isLBWE M hLBWE w (.and (.nom i) φ))

/-- Frame validity of $@_i \varphi \leftrightarrow
\langle B \rangle(i \wedge \varphi, \top) \vee (i \wedge \varphi)$ on every `LBWE` frame. -/
theorem validOnFrame_at_iff_bmod_top_or_of_isLBWE {F : Frame.{0, w} betaType}
    (hF : F ∈ lbweFrameClass) (i : Ω) (φ : PolyFormula betaType P Ω) :
    ValidOnFrame F
      (PolyFormula.iff (.at i φ) (.or (.bmod (.and (.nom i) φ) .top) (.and (.nom i) φ))) := by
  rw [validOnFrame_iff]; intro V w; rw [PolyFormula.satisfies_iff]
  exact satisfies_at_iff_bmod_top_or_of_isLBWE ⟨F, V⟩ (mem_lbweFrameClass_iff.mp hF) w i φ

/-- Recursive translation eliminating both $@_i$ and $\mathsf{E}$ from `PolyFormula betaType P Ω`
into the basic hybrid language $\mathcal{H}_\beta$. -/
def PolyFormula.elimAtEx : PolyFormula betaType P Ω → PolyFormula betaType P Ω
  | .top => .top | .var p => .var p | .nom i => .nom i
  | .neg φ => .neg φ.elimAtEx | .and φ ψ => .and φ.elimAtEx ψ.elimAtEx
  | .modal Δ args => .modal Δ (fun j ↦ (args j).elimAtEx)
  | .at i ψ => .or (.bmod (.and (.nom i) ψ.elimAtEx) .top) (.and (.nom i) ψ.elimAtEx)
  | .ex ψ => .or (.bmod ψ.elimAtEx .top) ψ.elimAtEx
theorem PolyFormula.elimAtEx_def (φ : PolyFormula betaType P Ω) :
    φ.elimAtEx = match φ with
      | .top => .top | .var p => .var p | .nom i => .nom i | .neg ψ => .neg ψ.elimAtEx
      | .and ψ₁ ψ₂ => .and ψ₁.elimAtEx ψ₂.elimAtEx
      | .modal Δ args => .modal Δ (fun j ↦ (args j).elimAtEx)
      | .at i ψ => .or (.bmod (.and (.nom i) ψ.elimAtEx) .top) (.and (.nom i) ψ.elimAtEx)
      | .ex ψ => .or (.bmod ψ.elimAtEx .top) ψ.elimAtEx := by cases φ <;> rfl
@[simp] theorem PolyFormula.elimAtEx_top :
    (PolyFormula.top : PolyFormula betaType P Ω).elimAtEx = .top := by rfl
@[simp, grind =] theorem PolyFormula.elimAtEx_var (p : P) :
    (PolyFormula.var p : PolyFormula betaType P Ω).elimAtEx = .var p := by rfl
@[simp, grind =] theorem PolyFormula.elimAtEx_nom (i : Ω) :
    (PolyFormula.nom i : PolyFormula betaType P Ω).elimAtEx = .nom i := by rfl
@[simp, grind =] theorem PolyFormula.elimAtEx_neg (φ : PolyFormula betaType P Ω) :
    φ.neg.elimAtEx = φ.elimAtEx.neg := by rfl
@[simp, grind =] theorem PolyFormula.elimAtEx_and (φ ψ : PolyFormula betaType P Ω) :
    (φ.and ψ).elimAtEx = φ.elimAtEx.and ψ.elimAtEx := by rfl
@[simp, grind =] theorem PolyFormula.elimAtEx_modal (Δ : betaType.Op)
    (args : Fin (betaType.arity Δ) → PolyFormula betaType P Ω) :
    (PolyFormula.modal Δ args).elimAtEx = .modal Δ (fun j ↦ (args j).elimAtEx) := by rfl
@[simp, grind =] theorem PolyFormula.elimAtEx_at (i : Ω) (ψ : PolyFormula betaType P Ω) :
    (PolyFormula.at i ψ).elimAtEx =
      .or (.bmod (.and (.nom i) ψ.elimAtEx) .top) (.and (.nom i) ψ.elimAtEx) := by rfl
@[simp, grind =] theorem PolyFormula.elimAtEx_ex (ψ : PolyFormula betaType P Ω) :
    ψ.ex.elimAtEx = .or (.bmod ψ.elimAtEx .top) ψ.elimAtEx := by rfl

/-- The operator-elimination translation lands in $\mathcal{H}_\beta$ (no $@$ and no $\mathsf{E}$).
-/
@[simp] theorem PolyFormula.isBasicHybrid_elimAtEx (φ : PolyFormula betaType P Ω) :
    φ.elimAtEx.IsBasicHybrid := by
  induction φ with
  | top | var | nom => simp
  | neg _ ih | modal _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | «at» _ _ ih | ex _ ih => simp [isBasicHybrid_or_iff, isBasicHybrid_bmod_iff, ih]

/-- The operator-elimination translation preserves and reflects purity. -/
@[simp, grind =] theorem PolyFormula.isPure_elimAtEx (φ : PolyFormula betaType P Ω) :
    φ.elimAtEx.IsPure ↔ φ.IsPure := by
  induction φ with
  | top | var | nom => simp
  | neg _ ih => simpa using ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | modal _ _ ih | «at» _ _ ih | ex _ ih => simp [ih]

/-- Basic-hybrid formulas are fixed points of `PolyFormula.elimAtEx`. -/
theorem PolyFormula.IsBasicHybrid.elimAtEx_eq {φ : PolyFormula betaType P Ω}
    (h : φ.IsBasicHybrid) : φ.elimAtEx = φ := by
  induction φ with
  | top | var | nom => rfl
  | neg _ ih => simp [ih (PolyFormula.isBasicHybrid_neg.mp h)]
  | and _ _ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := PolyFormula.isBasicHybrid_and.mp h; simp [ih₁ h₁, ih₂ h₂]
  | modal _ _ ih =>
      have hm := PolyFormula.isBasicHybrid_modal.mp h
      simp only [elimAtEx_modal]; congr; funext j; exact ih j (hm j)
  | «at» i ψ => exact False.elim (PolyFormula.isBasicHybrid_at i ψ h)
  | ex ψ => exact False.elim (PolyFormula.isBasicHybrid_ex ψ h)

/-- Purely modal formulas remain purely modal under `PolyFormula.elimAtEx`. -/
theorem PolyFormula.IsModalOnly.elimAtEx {φ : PolyFormula betaType P Ω}
    (h : φ.IsModalOnly) : φ.elimAtEx.IsModalOnly := by rwa [h.isBasicHybrid.elimAtEx_eq]

/-- Over any `LBWE` frame, `PolyFormula.elimAtEx` preserves pointwise truth at every world. -/
theorem PolyFormula.satisfies_elimAtEx_iff_of_isLBWE (M : Model.{0, v, v', w} betaType P Ω)
    (hLBWE : IsLBWE M.frame.toBetweenness) (w : M.frame.World) (φ : PolyFormula betaType P Ω) :
    PolyFormula.Satisfies M w φ.elimAtEx ↔ PolyFormula.Satisfies M w φ := by
  induction φ generalizing w with
  | top | var | nom => simp
  | neg _ ih => simp [ih w]
  | and _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | modal _ _ ih =>
      simp only [elimAtEx_modal, satisfies_modal]
      exact ⟨fun ⟨xs, hrel, hxs⟩ ↦ ⟨xs, hrel, fun j ↦ (ih j (xs j)).mp (hxs j)⟩,
        fun ⟨xs, hrel, hxs⟩ ↦ ⟨xs, hrel, fun j ↦ (ih j (xs j)).mpr (hxs j)⟩⟩
  | «at» i ψ ih =>
      rw [elimAtEx_at, ← satisfies_at_iff_bmod_top_or_of_isLBWE M hLBWE w i ψ.elimAtEx,
        satisfies_at, satisfies_at]; exact ih (M.val.nomVal i)
  | ex ψ ih =>
      rw [elimAtEx_ex, ← satisfies_ex_iff_bmod_top_or_of_isLBWE M hLBWE w ψ.elimAtEx,
        satisfies_ex, satisfies_ex]; exact exists_congr ih

/-- Over any `LBWE` frame, `PolyFormula.elimAtEx` preserves and reflects frame validity. -/
theorem validOnFrame_elimAtEx_iff_of_isLBWE {F : Frame.{0, w} betaType}
    (hF : F ∈ lbweFrameClass) (φ : PolyFormula betaType P Ω) :
    ValidOnFrame F φ.elimAtEx ↔ ValidOnFrame F φ := by
  simp only [validOnFrame_iff]
  exact forall_congr' fun V ↦ forall_congr' fun w ↦
    PolyFormula.satisfies_elimAtEx_iff_of_isLBWE ⟨F, V⟩ (mem_lbweFrameClass_iff.mp hF) w φ

end OperatorElimination

/-! ### Relative definability hierarchy and collapse to $\mathcal{H}_\beta$ over `LBWE` -/

section RelativeDefinability

variable {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}

/-- Pure formulas of the basic hybrid fragment $\mathcal{H}_\tau$. -/
def PolyFormula.IsPureBasicHybrid (φ : PolyFormula τ P Ω) : Prop := φ.IsPure ∧ φ.IsBasicHybrid
theorem PolyFormula.isPureBasicHybrid_def (φ : PolyFormula τ P Ω) :
    φ.IsPureBasicHybrid = (φ.IsPure ∧ φ.IsBasicHybrid) := by rfl
@[simp, grind =] theorem PolyFormula.isPureBasicHybrid_iff (φ : PolyFormula τ P Ω) :
    φ.IsPureBasicHybrid ↔ φ.IsPure ∧ φ.IsBasicHybrid := by rfl

/-- Relative modal ($\mathcal{L}_\tau$) definability of a frame class `K` within `L`. -/
def IsRelativelyModalDefinableOn (K L : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsModalOnly) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ
theorem isRelativelyModalDefinableOn_def (K L : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') :
    IsRelativelyModalDefinableOn K L P Ω = (∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsModalOnly) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl
@[simp, grind =] theorem isRelativelyModalDefinableOn_iff {K L : Set (Frame.{u, w} τ)} :
    IsRelativelyModalDefinableOn K L P Ω ↔ ∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsModalOnly) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

/-- Relative basic-hybrid ($\mathcal{H}_\tau$) definability of `K` within `L`. -/
def IsRelativelyBasicHybridDefinableOn (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsBasicHybrid) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ
theorem isRelativelyBasicHybridDefinableOn_def (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') : IsRelativelyBasicHybridDefinableOn K L P Ω = (∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsBasicHybrid) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl
@[simp, grind =] theorem isRelativelyBasicHybridDefinableOn_iff {K L : Set (Frame.{u, w} τ)} :
    IsRelativelyBasicHybridDefinableOn K L P Ω ↔ ∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsBasicHybrid) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

/-- Relative $\mathcal{H}_\tau(\mathsf{E})$-definability of `K` within `L`. -/
def IsRelativelyHybridExDefinableOn (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsHybridEx) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ
theorem isRelativelyHybridExDefinableOn_def (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') : IsRelativelyHybridExDefinableOn K L P Ω = (∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsHybridEx) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl
@[simp, grind =] theorem isRelativelyHybridExDefinableOn_iff {K L : Set (Frame.{u, w} τ)} :
    IsRelativelyHybridExDefinableOn K L P Ω ↔ ∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsHybridEx) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

/-- Relative $\mathcal{H}_\tau(@, \mathsf{E})$-definability of `K` within `L`. -/
def IsRelativelyHybridAtExDefinableOn (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ
theorem isRelativelyHybridAtExDefinableOn_def (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') : IsRelativelyHybridAtExDefinableOn K L P Ω =
      (∃ Φ : Set (PolyFormula τ P Ω), ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl
@[simp, grind =] theorem isRelativelyHybridAtExDefinableOn_iff {K L : Set (Frame.{u, w} τ)} :
    IsRelativelyHybridAtExDefinableOn K L P Ω ↔
      ∃ Φ : Set (PolyFormula τ P Ω), ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

/-- Relative pure basic-hybrid (pure $\mathcal{H}_\tau$) definability of `K` within `L`. -/
def IsRelativelyPureBasicHybridDefinableOn (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsPureBasicHybrid) ∧
    ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ
theorem isRelativelyPureBasicHybridDefinableOn_def (K L : Set (Frame.{u, w} τ)) (P : Type v)
    (Ω : Type v') : IsRelativelyPureBasicHybridDefinableOn K L P Ω = (∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsPureBasicHybrid) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl
@[simp, grind =] theorem isRelativelyPureBasicHybridDefinableOn_iff
    {K L : Set (Frame.{u, w} τ)} :
    IsRelativelyPureBasicHybridDefinableOn K L P Ω ↔ ∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsPureBasicHybrid) ∧ ∀ F ∈ L, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

theorem IsRelativelyModalDefinableOn.isRelativelyBasicHybridDefinableOn
    {K L : Set (Frame.{u, w} τ)} (h : IsRelativelyModalDefinableOn K L P Ω) :
    IsRelativelyBasicHybridDefinableOn K L P Ω :=
  let ⟨Φ, hΦ, hdef⟩ := isRelativelyModalDefinableOn_iff.mp h
  isRelativelyBasicHybridDefinableOn_iff.mpr ⟨Φ, fun φ hφ ↦ (hΦ φ hφ).isBasicHybrid, hdef⟩
theorem IsRelativelyPureBasicHybridDefinableOn.isRelativelyBasicHybridDefinableOn
    {K L : Set (Frame.{u, w} τ)} (h : IsRelativelyPureBasicHybridDefinableOn K L P Ω) :
    IsRelativelyBasicHybridDefinableOn K L P Ω :=
  let ⟨Φ, hΦ, hdef⟩ := isRelativelyPureBasicHybridDefinableOn_iff.mp h
  isRelativelyBasicHybridDefinableOn_iff.mpr
    ⟨Φ, fun φ hφ ↦ ((PolyFormula.isPureBasicHybrid_iff φ).mp (hΦ φ hφ)).2, hdef⟩
theorem IsRelativelyBasicHybridDefinableOn.isRelativelyHybridAtDefinableOn
    {K L : Set (Frame.{u, w} τ)} (h : IsRelativelyBasicHybridDefinableOn K L P Ω) :
    IsRelativelyHybridAtDefinableOn K L P Ω :=
  let ⟨Φ, hΦ, hdef⟩ := isRelativelyBasicHybridDefinableOn_iff.mp h
  isRelativelyHybridAtDefinableOn_iff.mpr ⟨Φ, fun φ hφ ↦ (hΦ φ hφ).isHybridAt, hdef⟩
theorem IsRelativelyBasicHybridDefinableOn.isRelativelyHybridExDefinableOn
    {K L : Set (Frame.{u, w} τ)} (h : IsRelativelyBasicHybridDefinableOn K L P Ω) :
    IsRelativelyHybridExDefinableOn K L P Ω :=
  let ⟨Φ, hΦ, hdef⟩ := isRelativelyBasicHybridDefinableOn_iff.mp h
  isRelativelyHybridExDefinableOn_iff.mpr ⟨Φ, fun φ hφ ↦ (hΦ φ hφ).isHybridEx, hdef⟩
theorem IsRelativelyHybridAtDefinableOn.isRelativelyHybridAtExDefinableOn
    {K L : Set (Frame.{u, w} τ)} (h : IsRelativelyHybridAtDefinableOn K L P Ω) :
    IsRelativelyHybridAtExDefinableOn K L P Ω :=
  let ⟨Φ, _, hdef⟩ := isRelativelyHybridAtDefinableOn_iff.mp h
  isRelativelyHybridAtExDefinableOn_iff.mpr ⟨Φ, hdef⟩
theorem IsRelativelyHybridExDefinableOn.isRelativelyHybridAtExDefinableOn
    {K L : Set (Frame.{u, w} τ)} (h : IsRelativelyHybridExDefinableOn K L P Ω) :
    IsRelativelyHybridAtExDefinableOn K L P Ω :=
  let ⟨Φ, _, hdef⟩ := isRelativelyHybridExDefinableOn_iff.mp h
  isRelativelyHybridAtExDefinableOn_iff.mpr ⟨Φ, hdef⟩

/-- Relative to `lbweFrameClass`, full $\mathcal{H}_\beta(@, \mathsf{E})$-definability collapses to
basic-hybrid $\mathcal{H}_\beta$-definability. -/
theorem isRelativelyHybridAtExDefinableOn_lbweFrameClass_iff {K : Set (Frame.{0, w} betaType)} :
    IsRelativelyHybridAtExDefinableOn K (lbweFrameClass.{w}) P Ω ↔
      IsRelativelyBasicHybridDefinableOn K (lbweFrameClass.{w}) P Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isRelativelyHybridAtDefinableOn.isRelativelyHybridAtExDefinableOn⟩
  obtain ⟨Φ, hdef⟩ := isRelativelyHybridAtExDefinableOn_iff.mp h
  refine isRelativelyBasicHybridDefinableOn_iff.mpr ⟨PolyFormula.elimAtEx '' Φ, ?_, ?_⟩
  · rintro _ ⟨φ, _, rfl⟩; exact φ.isBasicHybrid_elimAtEx
  · intro F hF; rw [hdef F hF, validOnFrameSet_iff, validOnFrameSet_iff]
    exact ⟨fun hv _ ⟨φ, hφ, hφeq⟩ ↦
        hφeq ▸ (validOnFrame_elimAtEx_iff_of_isLBWE hF φ).mpr (hv φ hφ),
      fun hv φ hφ ↦ (validOnFrame_elimAtEx_iff_of_isLBWE hF φ).mp (hv φ.elimAtEx ⟨φ, hφ, rfl⟩)⟩

/-- Relative to `lbweFrameClass`, $\mathcal{H}_\beta(@)$-definability is equivalent to
$\mathcal{H}_\beta$-definability. -/
theorem isRelativelyHybridAtDefinableOn_lbweFrameClass_iff {K : Set (Frame.{0, w} betaType)} :
    IsRelativelyHybridAtDefinableOn K (lbweFrameClass.{w}) P Ω ↔
      IsRelativelyBasicHybridDefinableOn K (lbweFrameClass.{w}) P Ω :=
  ⟨fun h ↦ isRelativelyHybridAtExDefinableOn_lbweFrameClass_iff.mp
    h.isRelativelyHybridAtExDefinableOn, fun h ↦ h.isRelativelyHybridAtDefinableOn⟩

/-- Relative to `lbweFrameClass`, $\mathcal{H}_\beta(\mathsf{E})$-definability is equivalent to
$\mathcal{H}_\beta$-definability. -/
theorem isRelativelyHybridExDefinableOn_lbweFrameClass_iff {K : Set (Frame.{0, w} betaType)} :
    IsRelativelyHybridExDefinableOn K (lbweFrameClass.{w}) P Ω ↔
      IsRelativelyBasicHybridDefinableOn K (lbweFrameClass.{w}) P Ω :=
  ⟨fun h ↦ isRelativelyHybridAtExDefinableOn_lbweFrameClass_iff.mp
    h.isRelativelyHybridAtExDefinableOn, fun h ↦ h.isRelativelyHybridExDefinableOn⟩

end RelativeDefinability

/-! ### Modal relative definability of density over `LBWE` -/

section ModalRelativeDensity

variable {P : Type v} {Ω : Type v'}

/-- Geometric content of a non-dense gap in an `LBWE` frame: if `B(a, x, y)` holds and no point
lies strictly between `x` and `y`, then under any valuation with `V(p) = {a, y}`, `x` and every
point strictly between `a` and `x` satisfy $\mathsf{C} p$, every point on the closed ray from `y`
away from `x` refutes $\mathsf{C} p$, and `x` refutes $\mathsf{C}\mathsf{C} p$. -/
theorem figure2_gap_refutes_conv_conv {F : Frame.{0, w} betaType} (hF : F ∈ lbweFrameClass)
    {V : Valuation F P Ω} {p : P} {a x y : F.World} (haxy : F.toBetweenness a x y)
    (hgap : ¬ ∃ z : F.World, F.toBetweenness x z y) (hVp : V.propVal p = ({a, y} : Set F.World)) :
    PolyFormula.Satisfies ⟨F, V⟩ x (.conv (.var p)) ∧
      (∀ u : F.World, F.toBetweenness a u x → PolyFormula.Satisfies ⟨F, V⟩ u (.conv (.var p))) ∧
      (∀ z : F.World, z = y ∨ F.toBetweenness x y z →
        ¬ PolyFormula.Satisfies ⟨F, V⟩ z (.conv (.var p))) ∧
      ¬ PolyFormula.Satisfies ⟨F, V⟩ x (.conv (.conv (.var p))) := by
  have h := mem_lbweFrameClass_iff.mp hF
  have hsat (u : F.World) :
      PolyFormula.Satisfies ⟨F, V⟩ u (.conv (.var p)) ↔ F.toBetweenness a u y := by
    rw [satisfies_conv_toBetweenness]
    simp only [PolyFormula.satisfies_var, hVp, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u₁, u₂, hbu, hu₁, hu₂⟩ ↦ ?_, fun hauy ↦ ⟨a, y, hauy, Or.inl rfl, Or.inr rfl⟩⟩
    have hu₁₂ := lbwe_ne_ends h hbu
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
    exacts [False.elim (hu₁₂ rfl), hbu, h.symm hbu, False.elim (hu₁₂ rfl)]
  refine ⟨(hsat x).mpr haxy,
    fun u haux ↦ (hsat u).mpr (h.symm (h.b5_prime (h.symm haxy) (h.symm haux))), ?_, ?_⟩
  · intro z hz hconv; have hazy := (hsat z).mp hconv
    rcases hz with rfl | hxyz
    exacts [lbwe_ne_right h hazy rfl, h.asym hazy (h.b4_prime haxy hxyz)]
  · intro hcc
    obtain ⟨u, w, huxw, hu_conv, hw_conv⟩ := satisfies_conv_toBetweenness.mp hcc
    have hauy := (hsat u).mp hu_conv; have hawy := (hsat w).mp hw_conv
    rcases h.proj_left haxy hawy with rfl | haxw | hawx
    · exact lbwe_ne_right h huxw rfl
    · rcases h.proj_right haxy haxw with rfl | hxwy | hxyw
      exacts [lbwe_ne_right h hawy rfl, hgap ⟨w, hxwy⟩,
        h.asym haxw (h.outerTrans hawy (h.symm hxyw))]
    · rcases h.proj_right hawy hawx with rfl | hwxy | hwyx
      · exact lbwe_ne_right h haxy rfl
      · rcases h.proj_right hwxy (h.symm huxw) with rfl | hxuy | hxyu
        exacts [lbwe_ne_right h hauy rfl, hgap ⟨u, hxuy⟩,
          h.asym haxy (h.symm (h.outerTrans hxyu (h.symm hauy)))]
      · exact h.asym haxy (h.symm (h.outerTrans (h.symm hwyx) (h.symm hawy)))

/-- Geometric content of refuting $\mathsf{C} p \to \mathsf{C}\mathsf{C} p$ in an `LBWE` frame: if
`B(y, x, z)` witnesses $x \Vdash \mathsf{C} p$ while $x \nVdash \mathsf{C}\mathsf{C} p$, then
either all points on the `y`-side of `x` refute $\mathsf{C} p$ (forcing a gap between `y` and `x`)
or all points on the `z`-side of `x` refute $\mathsf{C} p$ (forcing a gap between `x` and `z`). -/
theorem figure3_refute_conv_conv_witnesses_gap {F : Frame.{0, w} betaType}
    (hF : F ∈ lbweFrameClass) {V : Valuation F P Ω} {p : P} {y x z : F.World}
    (hyxz : F.toBetweenness y x z) (hy : y ∈ V.propVal p) (hz : z ∈ V.propVal p)
    (hncc : ¬ PolyFormula.Satisfies ⟨F, V⟩ x (.conv (.conv (.var p)))) :
    ({u : F.World | u = y ∨ F.toBetweenness u y x ∨ F.toBetweenness y u x} ∩
        (PolyFormula.conv (.var p)).truthSet ⟨F, V⟩ = ∅ ∧
      y ≠ x ∧ ¬ ∃ u : F.World, F.toBetweenness y u x) ∨
    ({w : F.World | w = z ∨ F.toBetweenness x w z ∨ F.toBetweenness x z w} ∩
        (PolyFormula.conv (.var p)).truthSet ⟨F, V⟩ = ∅ ∧
      x ≠ z ∧ ¬ ∃ w : F.World, F.toBetweenness x w z) := by
  have h := mem_lbweFrameClass_iff.mp hF
  have hside_disj :
      {u : F.World | u = y ∨ F.toBetweenness u y x ∨ F.toBetweenness y u x} ∩
          (PolyFormula.conv (.var p)).truthSet ⟨F, V⟩ = ∅ ∨
        {w : F.World | w = z ∨ F.toBetweenness x w z ∨ F.toBetweenness x z w} ∩
          (PolyFormula.conv (.var p)).truthSet ⟨F, V⟩ = ∅ := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨u, ⟨hu_side, hu_conv⟩⟩, ⟨w, ⟨hw_side, hw_conv⟩⟩⟩ := hboth
    have hyxw : F.toBetweenness y x w := by
      rcases hw_side with rfl | hxwz | hxzw
      exacts [hyxz, h.innerTrans hyxz hxwz, h.outerTrans hyxz hxzw]
    have huxw : F.toBetweenness u x w := by
      rcases hu_side with rfl | huyx | hyux
      exacts [hyxw, h.b4_prime huyx hyxw, h.symm (h.innerTrans (h.symm hyxw) (h.symm hyux))]
    exact hncc (satisfies_conv_toBetweenness.mpr ⟨u, w, huxw,
      PolyFormula.mem_truthSet_iff.mp hu_conv, PolyFormula.mem_truthSet_iff.mp hw_conv⟩)
  rcases hside_disj with hleft | hright
  · refine Or.inl ⟨hleft, lbwe_ne_left h hyxz, fun ⟨u, hyux⟩ ↦ ?_⟩
    exact Set.eq_empty_iff_forall_notMem.mp hleft u ⟨Or.inr (Or.inr hyux),
      PolyFormula.mem_truthSet_iff.mpr (satisfies_conv_toBetweenness.mpr
        ⟨y, z, h.symm (h.b5_prime (h.symm hyxz) (h.symm hyux)),
          PolyFormula.satisfies_var.mpr hy, PolyFormula.satisfies_var.mpr hz⟩)⟩
  · refine Or.inr ⟨hright, lbwe_ne_right h hyxz, fun ⟨w, hxwz⟩ ↦ ?_⟩
    exact Set.eq_empty_iff_forall_notMem.mp hright w ⟨Or.inr (Or.inl hxwz),
      PolyFormula.mem_truthSet_iff.mpr (satisfies_conv_toBetweenness.mpr
        ⟨y, z, h.b5_prime hyxz hxwz, PolyFormula.satisfies_var.mpr hy,
          PolyFormula.satisfies_var.mpr hz⟩)⟩

/-- Over any `LBWE` frame, density `(B8)` holds if and only if the purely modal formula
$\mathsf{C} p \to \mathsf{C}\mathsf{C} p$ is valid on the frame. -/
theorem isB8_iff_validOnFrame_conv_imp_conv_conv_of_isLBWE {F : Frame.{0, w} betaType}
    (hF : F ∈ lbweFrameClass) (p : P) :
    F ∈ b8FrameClass ↔ ValidOnFrame F
      (.imp (.conv (.var p)) (.conv (.conv (.var p))) : PolyFormula betaType P Ω) := by
  have h := mem_lbweFrameClass_iff.mp hF
  rw [mem_b8FrameClass_iff, isB8_iff, validOnFrame_iff]
  refine ⟨fun hb8 V x ↦ ?_, fun hvalid x y hxy ↦ ?_⟩
  · rw [PolyFormula.satisfies_imp]; intro hcp; by_contra hncc
    obtain ⟨y, z, hyxz, hy, hz⟩ := satisfies_conv_toBetweenness.mp hcp
    rcases figure3_refute_conv_conv_witnesses_gap hF hyxz
        (PolyFormula.satisfies_var.mp hy) (PolyFormula.satisfies_var.mp hz) hncc with
      ⟨_, hyx, hgap⟩ | ⟨_, hxz, hgap⟩
    exacts [hgap (hb8 y x hyx), hgap (hb8 x z hxz)]
  · by_contra hgap
    have hgap' : ¬ ∃ z : F.World, F.toBetweenness y z x := fun ⟨z, hzyx⟩ ↦ hgap ⟨z, h.symm hzyx⟩
    have hrefute {s t u : F.World} (hstu : F.toBetweenness s t u)
        (hng : ¬ ∃ z : F.World, F.toBetweenness t z u) : False := by
      let V : Valuation F P Ω := ⟨fun _ ↦ {s, u}, fun _ ↦ t⟩
      obtain ⟨hcp, _, _, hncc⟩ := figure2_gap_refutes_conv_conv (V := V) (p := p) hF hstu hng rfl
      exact hncc ((PolyFormula.satisfies_imp.mp (hvalid V t)) hcp)
    obtain ⟨a, b, hab⟩ := h.unbounded x
    by_cases hby : b = y
    · subst hby; exact hrefute hab hgap
    · by_cases hay : a = y
      · subst hay; exact hrefute (h.symm hab) hgap
      · rcases h.linear ((pairwiseDistinct_iff a x y).mpr ⟨lbwe_ne_left h hab, hay, hxy⟩) with
          haxy | hayx | hxay
        exacts [hrefute haxy hgap, hrefute hayx hgap', hgap ⟨a, hxay⟩]

/-- Ternary-relation (`BhFormula`) formulation of modal relative density over `LBWE`. -/
theorem isB8_iff_bhValidOnFrame_conv_imp_conv_conv_of_isLBWE {W : Type w} [Nonempty W]
    {B : W → W → W → Prop} (hB : IsLBWE B) (p : P) :
    IsB8 B ↔
      (BhFormula.imp (.conv (.var p)) (.conv (.conv (.var p))) : BhFormula P Ω).ValidOnFrame B := by
  rw [← BhFormula.validOnFrame_toPoly_iff]
  simpa [mem_b8FrameClass_iff] using isB8_iff_validOnFrame_conv_imp_conv_conv_of_isLBWE
    (F := Frame.ofBetweenness B) (Ω := Ω) (by simpa [mem_lbweFrameClass_iff] using hB) p

/-- Over `lbweFrameClass`, membership in `dlbweFrameClass` is characterized by frame validity of
$\mathsf{C} p \to \mathsf{C}\mathsf{C} p$. -/
theorem mem_dlbweFrameClass_iff_validOnFrame_conv_imp_conv_conv_of_lbwe
    {F : Frame.{0, w} betaType} (hF : F ∈ lbweFrameClass) (p : P) :
    F ∈ dlbweFrameClass ↔ ValidOnFrame F
      (.imp (.conv (.var p)) (.conv (.conv (.var p))) : PolyFormula betaType P Ω) := by
  rw [mem_dlbweFrameClass_iff, isDLBWE_iff, and_iff_right (mem_lbweFrameClass_iff.mp hF),
    ← mem_b8FrameClass_iff]
  exact isB8_iff_validOnFrame_conv_imp_conv_conv_of_isLBWE hF p

/-- The density class `b8FrameClass` is modally definable relative to `lbweFrameClass`. -/
theorem isRelativelyModalDefinableOn_b8FrameClass_lbweFrameClass
    (P : Type v) (Ω : Type v') [Nonempty P] :
    IsRelativelyModalDefinableOn (b8FrameClass.{w}) (lbweFrameClass.{w}) P Ω := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine isRelativelyModalDefinableOn_iff.mpr
    ⟨{PolyFormula.imp (.conv (.var p)) (.conv (.conv (.var p)))},
      fun φ hφ ↦ by rw [Set.mem_singleton_iff.mp hφ]; simp, fun F hF ↦ ?_⟩
  rw [validOnFrameSet_iff]; simp only [Set.mem_singleton_iff, forall_eq]
  exact isB8_iff_validOnFrame_conv_imp_conv_conv_of_isLBWE hF p

/-- The class `dlbweFrameClass` is modally definable relative to `lbweFrameClass`. -/
theorem isRelativelyModalDefinableOn_dlbweFrameClass_lbweFrameClass
    (P : Type v) (Ω : Type v') [Nonempty P] :
    IsRelativelyModalDefinableOn (dlbweFrameClass.{w}) (lbweFrameClass.{w}) P Ω := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine isRelativelyModalDefinableOn_iff.mpr
    ⟨{PolyFormula.imp (.conv (.var p)) (.conv (.conv (.var p)))},
      fun φ hφ ↦ by rw [Set.mem_singleton_iff.mp hφ]; simp, fun F hF ↦ ?_⟩
  rw [validOnFrameSet_iff]; simp only [Set.mem_singleton_iff, forall_eq]
  exact mem_dlbweFrameClass_iff_validOnFrame_conv_imp_conv_conv_of_lbwe hF p

end ModalRelativeDensity

/-! ### Sahlqvist--van Benthem correspondence for `(HB8')` and pure $\mathcal{H}_\beta$ density -/

section SahlqvistHB8Prime

variable {P : Type v} {Ω : Type v'}

/-- First-order Sahlqvist correspondent of $\mathsf{C} p \to \mathsf{C}\mathsf{C} p$ on an
arbitrary `betaType`-frame `F`. -/
def SahlqvistConvImpConvConvFO (F : Frame.{0, w} betaType) : Prop :=
  ∀ x y z : F.World, F.toBetweenness y x z →
    ∃ u v : F.World, F.toBetweenness u x v ∧
      (∃ a b : F.World, (a = y ∨ a = z) ∧ (b = y ∨ b = z) ∧ F.toBetweenness a u b) ∧
      (∃ c d : F.World, (c = y ∨ c = z) ∧ (d = y ∨ d = z) ∧ F.toBetweenness c v d)
theorem sahlqvistConvImpConvConvFO_def (F : Frame.{0, w} betaType) :
    SahlqvistConvImpConvConvFO F = (∀ x y z : F.World, F.toBetweenness y x z →
      ∃ u v : F.World, F.toBetweenness u x v ∧
        (∃ a b : F.World, (a = y ∨ a = z) ∧ (b = y ∨ b = z) ∧ F.toBetweenness a u b) ∧
        (∃ c d : F.World, (c = y ∨ c = z) ∧ (d = y ∨ d = z) ∧ F.toBetweenness c v d)) := by rfl
@[simp, grind =] theorem sahlqvistConvImpConvConvFO_iff (F : Frame.{0, w} betaType) :
    SahlqvistConvImpConvConvFO F ↔ ∀ x y z : F.World, F.toBetweenness y x z →
      ∃ u v : F.World, F.toBetweenness u x v ∧
        (∃ a b : F.World, (a = y ∨ a = z) ∧ (b = y ∨ b = z) ∧ F.toBetweenness a u b) ∧
        (∃ c d : F.World, (c = y ∨ c = z) ∧ (d = y ∨ d = z) ∧ F.toBetweenness c v d) := by rfl

/-- Sahlqvist--van Benthem first-order correspondence for $\mathsf{C} p \to \mathsf{C}\mathsf{C} p$
on an arbitrary `betaType`-frame (without assuming `LBWE`). -/
theorem sahlqvist_conv_imp_conv_conv_fo_iff (F : Frame.{0, w} betaType) (p : P) :
    ValidOnFrame F (.imp (.conv (.var p)) (.conv (.conv (.var p))) : PolyFormula betaType P Ω) ↔
      SahlqvistConvImpConvConvFO F := by
  rw [validOnFrame_iff, sahlqvistConvImpConvConvFO_iff]
  refine ⟨fun hvalid x y z hyxz ↦ ?_, fun hfo V x ↦ ?_⟩
  · let V : Valuation F P Ω := ⟨fun _ ↦ {y, z}, fun _ ↦ x⟩
    have memV {q : F.World} (hq : PolyFormula.Satisfies ⟨F, V⟩ q (.var p)) : q = y ∨ q = z := by
      simpa [V] using PolyFormula.satisfies_var.mp hq
    have hx_cp : PolyFormula.Satisfies ⟨F, V⟩ x (.conv (.var p)) :=
      satisfies_conv_toBetweenness.mpr ⟨y, z, hyxz,
        PolyFormula.satisfies_var.mpr (Or.inl rfl), PolyFormula.satisfies_var.mpr (Or.inr rfl)⟩
    obtain ⟨u, v, huxv, hu, hv⟩ :=
      satisfies_conv_toBetweenness.mp ((PolyFormula.satisfies_imp.mp (hvalid V x)) hx_cp)
    obtain ⟨a, b, haub, ha, hb⟩ := satisfies_conv_toBetweenness.mp hu
    obtain ⟨c, d, hcvd, hc, hd⟩ := satisfies_conv_toBetweenness.mp hv
    exact ⟨u, v, huxv, ⟨a, b, memV ha, memV hb, haub⟩, ⟨c, d, memV hc, memV hd, hcvd⟩⟩
  · rw [PolyFormula.satisfies_imp]; intro hcp
    obtain ⟨y, z, hyxz, hy, hz⟩ := satisfies_conv_toBetweenness.mp hcp
    obtain ⟨u, v, huxv, ⟨a, b, ha, hb, haub⟩, ⟨c, d, hc, hd, hcvd⟩⟩ := hfo x y z hyxz
    have hsub {q : F.World} (hq : q = y ∨ q = z) : PolyFormula.Satisfies ⟨F, V⟩ q (.var p) := by
      rcases hq with rfl | rfl <;> assumption
    exact satisfies_conv_toBetweenness.mpr ⟨u, v, huxv,
      satisfies_conv_toBetweenness.mpr ⟨a, b, haub, hsub ha, hsub hb⟩,
      satisfies_conv_toBetweenness.mpr ⟨c, d, hcvd, hsub hc, hsub hd⟩⟩

/-- On any `betaType`-frame `F`, `SahlqvistConvImpConvConvFO F` implies frame validity of
$(\mathtt{HB8'})$ for every pair of nominals `i, j : Ω`. -/
theorem validOnFrame_axHB8'_of_sahlqvistFO {F : Frame.{0, w} betaType}
    (hfo : SahlqvistConvImpConvConvFO F) (i j : Ω) :
    ValidOnFrame F (BhFormula.axHB8' i j : BhFormula P Ω).toPoly := by
  rw [BhFormula.axHB8'_def]
  simp only [BhFormula.toPoly_imp, BhFormula.toPoly_bmod, BhFormula.toPoly_conv,
    BhFormula.toPoly_or, BhFormula.toPoly_nom, validOnFrame_iff, PolyFormula.satisfies_imp]
  intro V x hbij; obtain ⟨y, z, hyxz, hy, hz⟩ := satisfies_bmod_toBetweenness.mp hbij
  rw [PolyFormula.satisfies_nom.mp hy, PolyFormula.satisfies_nom.mp hz] at hyxz
  obtain ⟨u, v, huxv, ⟨a, b, ha, hb, haub⟩, ⟨c, d, hc, hd, hcvd⟩⟩ :=
    (sahlqvistConvImpConvConvFO_iff F).mp hfo x (V.nomVal i) (V.nomVal j) hyxz
  have hor {q : F.World} (hq : q = V.nomVal i ∨ q = V.nomVal j) :
      PolyFormula.Satisfies ⟨F, V⟩ q (.or (.nom i) (.nom j)) :=
    PolyFormula.satisfies_or.mpr
      (hq.imp PolyFormula.satisfies_nom.mpr PolyFormula.satisfies_nom.mpr)
  exact satisfies_conv_toBetweenness.mpr ⟨u, v, huxv,
    satisfies_conv_toBetweenness.mpr ⟨a, b, haub, hor ha, hor hb⟩,
    satisfies_conv_toBetweenness.mpr ⟨c, d, hcvd, hor hc, hor hd⟩⟩

/-- On any `betaType`-frame `F` and distinct nominals `i ≠ j`, frame validity of $(\mathtt{HB8'})$
is equivalent to `SahlqvistConvImpConvConvFO F`. -/
theorem validOnFrame_axHB8'_iff_sahlqvistFO_of_ne (F : Frame.{0, w} betaType)
    {i j : Ω} (hij : i ≠ j) :
    ValidOnFrame F (BhFormula.axHB8' i j : BhFormula P Ω).toPoly ↔
      SahlqvistConvImpConvConvFO F := by
  classical
  refine ⟨fun hvalid ↦ (sahlqvistConvImpConvConvFO_iff F).mpr fun x y z hyxz ↦ ?_,
    fun hfo ↦ validOnFrame_axHB8'_of_sahlqvistFO hfo i j⟩
  let V : Valuation F P Ω := ⟨fun _ ↦ ∅, fun k ↦ if k = i then y else if k = j then z else x⟩
  have hVi : V.nomVal i = y := by simp [V]
  have hVj : V.nomVal j = z := by simp [V, hij.symm]
  have hv := (validOnFrame_iff.mp hvalid) V x; rw [BhFormula.axHB8'_def] at hv
  simp only [BhFormula.toPoly_imp, BhFormula.toPoly_bmod, BhFormula.toPoly_conv,
    BhFormula.toPoly_or, BhFormula.toPoly_nom, PolyFormula.satisfies_imp] at hv
  have hbij : PolyFormula.Satisfies ⟨F, V⟩ x (.bmod (.nom i) (.nom j)) :=
    satisfies_bmod_toBetweenness.mpr
      ⟨y, z, hyxz, PolyFormula.satisfies_nom.mpr hVi.symm, PolyFormula.satisfies_nom.mpr hVj.symm⟩
  obtain ⟨u, v, huxv, hu, hv'⟩ := satisfies_conv_toBetweenness.mp (hv hbij)
  obtain ⟨a, b, haub, ha, hb⟩ := satisfies_conv_toBetweenness.mp hu
  obtain ⟨c, d, hcvd, hc, hd⟩ := satisfies_conv_toBetweenness.mp hv'
  simp only [PolyFormula.satisfies_or, PolyFormula.satisfies_nom, hVi, hVj] at ha hb hc hd
  exact ⟨u, v, huxv, ⟨a, b, ha, hb, haub⟩, ⟨c, d, hc, hd, hcvd⟩⟩

/-- Sahlqvist--van Benthem correspondence on an arbitrary `betaType`-frame `F`: for distinct
nominals `i ≠ j`, frame validity of $\mathsf{C} p \to \mathsf{C}\mathsf{C} p$ is equivalent to
model validity of $\langle B \rangle(i, j) \to \mathsf{C}\mathsf{C}(i \vee j)$ under all
valuations. -/
theorem validOnFrame_conv_imp_conv_conv_iff_validInModel_bmod_nom_imp_conv_conv
    (F : Frame.{0, w} betaType) (p : P) {i j : Ω} (hij : i ≠ j) :
    ValidOnFrame F (.imp (.conv (.var p)) (.conv (.conv (.var p))) : PolyFormula betaType P Ω) ↔
      (∀ V : Valuation F P Ω, ValidInModel ⟨F, V⟩
        (.imp (.bmod (.nom i) (.nom j)) (.conv (.conv (.or (.nom i) (.nom j)))))) := by
  rw [sahlqvist_conv_imp_conv_conv_fo_iff F p,
    ← validOnFrame_axHB8'_iff_sahlqvistFO_of_ne (P := P) F hij, BhFormula.axHB8'_def]
  simp only [BhFormula.toPoly_imp, BhFormula.toPoly_bmod, BhFormula.toPoly_conv,
    BhFormula.toPoly_or, BhFormula.toPoly_nom]; rw [validOnFrame_def]

/-- Sahlqvist--van Benthem correspondence on an arbitrary `betaType`-frame `F` for distinct
nominals `i ≠ j`. -/
theorem validOnFrame_conv_imp_conv_conv_iff_axHB8'_of_ne
    (F : Frame.{0, w} betaType) (p : P) {i j : Ω} (hij : i ≠ j) :
    ValidOnFrame F (.imp (.conv (.var p)) (.conv (.conv (.var p))) : PolyFormula betaType P Ω) ↔
      ValidOnFrame F (BhFormula.axHB8' i j : BhFormula P Ω).toPoly :=
  (sahlqvist_conv_imp_conv_conv_fo_iff F p).trans
    (validOnFrame_axHB8'_iff_sahlqvistFO_of_ne (P := P) F hij).symm

/-- Quantified Sahlqvist--van Benthem correspondence on an arbitrary `betaType`-frame `F` over a
nontrivial nominal supply. -/
theorem validOnFrame_conv_imp_conv_conv_iff_axHB8'
    (F : Frame.{0, w} betaType) (p : P) [Nontrivial Ω] :
    ValidOnFrame F (.imp (.conv (.var p)) (.conv (.conv (.var p))) : PolyFormula betaType P Ω) ↔
      ∀ i j : Ω, ValidOnFrame F (BhFormula.axHB8' i j : BhFormula P Ω).toPoly := by
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne Ω; rw [sahlqvist_conv_imp_conv_conv_fo_iff F p]
  exact ⟨fun hfo i j ↦ validOnFrame_axHB8'_of_sahlqvistFO hfo i j,
    fun hall ↦ (validOnFrame_axHB8'_iff_sahlqvistFO_of_ne (P := P) F hij₀).mp (hall i₀ j₀)⟩

/-- Ternary-relation (`BhFormula`) Sahlqvist--van Benthem correspondence for distinct `i ≠ j`. -/
theorem bhValidOnFrame_conv_imp_conv_conv_iff_axHB8'_of_ne {W : Type w} [Nonempty W]
    (B : W → W → W → Prop) (p : P) {i j : Ω} (hij : i ≠ j) :
    (BhFormula.imp (.conv (.var p)) (.conv (.conv (.var p))) : BhFormula P Ω).ValidOnFrame B ↔
      (BhFormula.axHB8' i j : BhFormula P Ω).ValidOnFrame B := by
  simp only [← BhFormula.validOnFrame_toPoly_iff, BhFormula.toPoly_imp, BhFormula.toPoly_conv,
    BhFormula.toPoly_var]
  exact validOnFrame_conv_imp_conv_conv_iff_axHB8'_of_ne (Frame.ofBetweenness B) p hij

/-- Quantified `BhFormula` Sahlqvist--van Benthem correspondence over a nontrivial nominal supply.
-/
theorem bhValidOnFrame_conv_imp_conv_conv_iff_axHB8' {W : Type w} [Nonempty W]
    (B : W → W → W → Prop) (p : P) [Nontrivial Ω] :
    (BhFormula.imp (.conv (.var p)) (.conv (.conv (.var p))) : BhFormula P Ω).ValidOnFrame B ↔
      ∀ i j : Ω, (BhFormula.axHB8' i j : BhFormula P Ω).ValidOnFrame B := by
  simp only [← BhFormula.validOnFrame_toPoly_iff, BhFormula.toPoly_imp, BhFormula.toPoly_conv,
    BhFormula.toPoly_var]
  exact validOnFrame_conv_imp_conv_conv_iff_axHB8' (Frame.ofBetweenness B) p

/-- Over any `LBWE` frame and distinct nominals `i ≠ j`, density `(B8)` holds if and only if
`(BhFormula.axHB8' i j).toPoly` is valid on the frame. -/
theorem isB8_iff_validOnFrame_axHB8'_of_isLBWE {F : Frame.{0, w} betaType}
    (hF : F ∈ lbweFrameClass) {i j : Ω} (hij : i ≠ j) :
    F ∈ b8FrameClass ↔ ValidOnFrame F (BhFormula.axHB8' i j : BhFormula P Ω).toPoly := by
  have h1 := isB8_iff_validOnFrame_conv_imp_conv_conv_of_isLBWE (Ω := Ω) hF ()
  have h2 := validOnFrame_conv_imp_conv_conv_iff_axHB8'_of_ne
    (P := PUnit.{1}) (Ω := Ω) F () hij
  have h3 : ValidOnFrame F (BhFormula.axHB8' i j : BhFormula PUnit.{1} Ω).toPoly ↔
      ValidOnFrame F (BhFormula.axHB8' i j : BhFormula P Ω).toPoly := by
    rw [validOnFrame_axHB8'_iff_sahlqvistFO_of_ne F hij,
      validOnFrame_axHB8'_iff_sahlqvistFO_of_ne F hij]
  exact h1.trans (h2.trans h3)

/-- Ternary-relation (`BhFormula`) formulation of relative density via `BhFormula.axHB8' i j`. -/
theorem isB8_iff_bhValidOnFrame_axHB8'_of_isLBWE {W : Type w} [Nonempty W]
    {B : W → W → W → Prop} (hB : IsLBWE B) {i j : Ω} (hij : i ≠ j) :
    IsB8 B ↔ (BhFormula.axHB8' i j : BhFormula P Ω).ValidOnFrame B := by
  rw [← BhFormula.validOnFrame_toPoly_iff]
  simpa [mem_b8FrameClass_iff] using
    isB8_iff_validOnFrame_axHB8'_of_isLBWE (P := P) (F := Frame.ofBetweenness B)
      (by simpa [mem_lbweFrameClass_iff] using hB) hij

/-- `(BhFormula.axHB8' i j).toPoly` belongs to the basic-hybrid fragment $\mathcal{H}_\beta$. -/
@[simp] theorem isBasicHybrid_toPoly_axHB8' (i j : Ω) :
    ((BhFormula.axHB8' i j : BhFormula P Ω).toPoly).IsBasicHybrid := by
  rw [BhFormula.axHB8'_def]
  simp [isBasicHybrid_imp_iff, isBasicHybrid_bmod_iff, isBasicHybrid_conv_iff, isBasicHybrid_or_iff]

/-- `(BhFormula.axHB8' i j).toPoly` belongs to the pure basic-hybrid fragment $\mathcal{H}_\beta$.
-/
theorem isPureBasicHybrid_toPoly_axHB8' (i j : Ω) :
    ((BhFormula.axHB8' i j : BhFormula P Ω).toPoly).IsPureBasicHybrid := by
  rw [PolyFormula.isPureBasicHybrid_iff]
  exact ⟨(BhFormula.toPoly_isPure_iff _).mpr (BhFormula.isPure_axHB8' i j),
    isBasicHybrid_toPoly_axHB8' i j⟩

/-- Over `lbweFrameClass`, `b8FrameClass` is definable by a single pure basic-hybrid formula in
$\mathcal{H}_\beta$ whenever two distinct nominals are available. -/
theorem isRelativelyPureBasicHybridDefinableOn_b8FrameClass_lbweFrameClass
    (P : Type v) (Ω : Type v') [Nontrivial Ω] :
    IsRelativelyPureBasicHybridDefinableOn (b8FrameClass.{w}) (lbweFrameClass.{w}) P Ω := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne Ω
  refine isRelativelyPureBasicHybridDefinableOn_iff.mpr
    ⟨{(BhFormula.axHB8' i j : BhFormula P Ω).toPoly},
      fun φ hφ ↦ by rw [Set.mem_singleton_iff.mp hφ]; exact isPureBasicHybrid_toPoly_axHB8' i j,
      fun F hF ↦ ?_⟩
  rw [validOnFrameSet_iff]; simp only [Set.mem_singleton_iff, forall_eq]
  exact isB8_iff_validOnFrame_axHB8'_of_isLBWE hF hij

/-- Over `lbweFrameClass`, `dlbweFrameClass` is definable by a single pure basic-hybrid formula in
$\mathcal{H}_\beta$ whenever two distinct nominals are available. -/
theorem isRelativelyPureBasicHybridDefinableOn_dlbweFrameClass_lbweFrameClass
    (P : Type v) (Ω : Type v') [Nontrivial Ω] :
    IsRelativelyPureBasicHybridDefinableOn (dlbweFrameClass.{w}) (lbweFrameClass.{w}) P Ω := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne Ω
  refine isRelativelyPureBasicHybridDefinableOn_iff.mpr
    ⟨{(BhFormula.axHB8' i j : BhFormula P Ω).toPoly},
      fun φ hφ ↦ by rw [Set.mem_singleton_iff.mp hφ]; exact isPureBasicHybrid_toPoly_axHB8' i j,
      fun F hF ↦ ?_⟩
  rw [validOnFrameSet_iff, mem_dlbweFrameClass_iff, isDLBWE_iff,
    and_iff_right (mem_lbweFrameClass_iff.mp hF), ← mem_b8FrameClass_iff]
  simp only [Set.mem_singleton_iff, forall_eq]; exact isB8_iff_validOnFrame_axHB8'_of_isLBWE hF hij

/-- Neither $\mathsf{C} p \to \mathsf{C}\mathsf{C} p$ nor $(\mathtt{HB8'})$ defines density
directly outside `LBWE`: on `(Bool, fun _ _ _ ↦ False)`, both are valid yet `(B8)` fails. -/
theorem not_direct_density_conv_imp_conv_conv_and_axHB8' (P : Type v) (Ω : Type v') :
    let F : Frame.{0, 0} betaType := Frame.ofBetweenness (fun (_ _ _ : Bool) ↦ False)
    (∀ p : P, ValidOnFrame F
      (.imp (.conv (.var p)) (.conv (.conv (.var p))) : PolyFormula betaType P Ω)) ∧
    (∀ i j : Ω, ValidOnFrame F (BhFormula.axHB8' i j : BhFormula P Ω).toPoly) ∧
    F ∉ b8FrameClass := by
  intro F
  have hfo := (sahlqvistConvImpConvConvFO_iff F).mpr fun _ _ _ hB ↦ False.elim hB
  refine ⟨fun p ↦ (sahlqvist_conv_imp_conv_conv_fo_iff F p).mpr hfo,
    fun i j ↦ validOnFrame_axHB8'_of_sahlqvistFO hfo i j, ?_⟩
  rw [mem_b8FrameClass_iff, Frame.toBetweenness_ofBetweenness, isB8_iff]
  exact fun hb8 ↦ let ⟨_, hfalse⟩ := hb8 false true Bool.false_ne_true; hfalse

/-- Non-vacuity witness on genuine `LBWE` frames: `(ℤ, betweenOfLt)` lies in
`lbweFrameClass \ b8FrameClass` and refutes both formulas (for `i ≠ j`), whereas
`(ℚ, betweenOfLt)` lies in `dlbweFrameClass` and validates both. -/
theorem integer_and_rational_relative_density_witnesses (p : P) {i j : Ω} (hij : i ≠ j) :
    let Fℤ : Frame.{0, 0} betaType := Frame.ofBetweenness (betweenOfLt : ℤ → ℤ → ℤ → Prop)
    let Fℚ : Frame.{0, 0} betaType := Frame.ofBetweenness (betweenOfLt : ℚ → ℚ → ℚ → Prop)
    Fℤ ∈ lbweFrameClass ∧ Fℤ ∉ b8FrameClass ∧
      ¬ ValidOnFrame Fℤ
          (.imp (.conv (.var p)) (.conv (.conv (.var p))) : PolyFormula betaType P Ω) ∧
      ¬ ValidOnFrame Fℤ (BhFormula.axHB8' i j : BhFormula P Ω).toPoly ∧
      Fℚ ∈ dlbweFrameClass ∧
      ValidOnFrame Fℚ
          (.imp (.conv (.var p)) (.conv (.conv (.var p))) : PolyFormula betaType P Ω) ∧
      ValidOnFrame Fℚ (BhFormula.axHB8' i j : BhFormula P Ω).toPoly := by
  intro Fℤ Fℚ
  have hℤ_lbwe : Fℤ ∈ lbweFrameClass := by
    rw [mem_lbweFrameClass_iff, Frame.toBetweenness_ofBetweenness]; exact isLBWE_betweenOfLt
  have hℤ_nb8 : Fℤ ∉ b8FrameClass := by
    rw [mem_b8FrameClass_iff, Frame.toBetweenness_ofBetweenness, isB8_iff]
    intro hb8; obtain ⟨z, h0z1⟩ := hb8 (0 : ℤ) 1 (by decide)
    rcases (betweenOfLt_iff (0 : ℤ) z 1).mp h0z1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hℚ_dlbwe : Fℚ ∈ dlbweFrameClass := by
    rw [mem_dlbweFrameClass_iff, Frame.toBetweenness_ofBetweenness]; exact isDLBWE_betweenOfLt
  have hℚ_lbwe := mem_lbweFrameClass_iff.mpr (mem_dlbweFrameClass_iff.mp hℚ_dlbwe).toIsLBWE
  exact ⟨hℤ_lbwe, hℤ_nb8,
    (isB8_iff_validOnFrame_conv_imp_conv_conv_of_isLBWE hℤ_lbwe p).not.mp hℤ_nb8,
    (isB8_iff_validOnFrame_axHB8'_of_isLBWE hℤ_lbwe hij).not.mp hℤ_nb8, hℚ_dlbwe,
    (mem_dlbweFrameClass_iff_validOnFrame_conv_imp_conv_conv_of_lbwe hℚ_lbwe p).mp hℚ_dlbwe,
    (isB8_iff_validOnFrame_axHB8'_of_isLBWE hℚ_lbwe hij).mp
      (mem_b8FrameClass_iff.mpr (mem_dlbweFrameClass_iff.mp hℚ_dlbwe).b8)⟩

end SahlqvistHB8Prime

end Papers.arxiv_2410_20837

end
