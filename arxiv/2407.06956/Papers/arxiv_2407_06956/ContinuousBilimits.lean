module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó,
   "Continuous and algebraic domains in univalent foundations", arXiv:2407.06956,
   https://arxiv.org/abs/2407.06956, DOI: https://doi.org/10.1016/j.jpaa.2025.108072. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06956.Bilimits
public import Papers.arxiv_2407_06956.SmallBases

/-!
# Structurally Continuous and Algebraic Bilimits (Section 9.1)

Formalization of Section 9.1 (`\label{sec:structurally-continuous-and-algebraic-bilimits}`,
lines 4046–4226) of Tom de Jong and Martín Hötzel Escardó,
*Continuous and algebraic domains in univalent foundations*
(`submission.tex`, `arXiv:2407.06956`).

## Main declarations

- **Bilimit approximation families** (Sec. 9.1, ll. 4065–4069): `bilimitApproxIdx`,
  `bilimitApproxIdx_def`, `bilimitApproxFam`, `bilimitApproxFam_apply`, `bilimitIndFam`,
  `bilimitIndFam_idx`, `bilimitIndFam_family`.
- **Directedness, approximation, and compactness in bilimits** (Sec. 9.1, ll. 4071–4143):
  `bilimitEmb_wayBelow_iff`, `bilimitEmb_isCompact_iff`, `bilimitApproxFam_isDirected`,
  `bilimitApproxFam_isSupremum`, `bilimitApproxFam_wayBelow`,
  `bilimitApproxFam_directed_approximates` (`\label{infty-family-directed-sup}`),
  `bilimitApproxFam_isCompact` (`\label{infty-family-compact}`).
- **Continuity data, algebraicity data, and small bases of bilimits** (Sec. 9.1, ll. 4145–4226):
  `bilimitDCPO_continuityData`, `bilimitDCPO_algebraicityData`
  (`\label{structurally-continuous-bilimit}`), `bilimitDCPO_smallBasis`,
  `bilimitDCPO_smallBasis_idx`, `bilimitDCPO_smallBasis_apply`,
  `bilimitDCPO_smallCompactBasis`, `bilimitDCPO_smallCompactBasis_idx`,
  `bilimitDCPO_smallCompactBasis_apply` (`\label{bilimit-has-small-basis}`).
- **Concrete non-vacuity benchmarks**: `omegaToPowersetTwoDiagram`,
  `omegaToPowersetTwo_smallCompactBasis`, `omegaToPowersetTwo_smallBasis`,
  `omegaToPowersetTwo_algebraicityData`, `omegaToPowersetTwo_continuityData`,
  `omegaToPowersetTwo_nontrivial_wayBelow`.

## Source correspondence

- Section 9.1 (`\label{sec:structurally-continuous-and-algebraic-bilimits}`, ll. 4046–4226):
  - `J_∞` and `α_∞` (ll. 4065–4069) -> `bilimitApproxIdx`, `bilimitApproxFam`, `bilimitIndFam`.
  - `\label{infty-family-directed-sup}` (ll. 4071–4133) -> `bilimitApproxFam_isDirected`,
    `bilimitApproxFam_isSupremum`, `bilimitApproxFam_wayBelow`,
    `bilimitApproxFam_directed_approximates`.
  - `\label{infty-family-compact}` (ll. 4135–4143) -> `bilimitApproxFam_isCompact`.
  - `\label{structurally-continuous-bilimit}` (ll. 4145–4157) ->
    `bilimitDCPO_continuityData`, `bilimitDCPO_algebraicityData`.
  - `\label{bilimit-has-small-basis}` (ll. 4164–4226) -> `bilimitDCPO_smallBasis`,
    `bilimitDCPO_smallCompactBasis`.
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t w

/-! ### Approximation families in bilimits (Sec. 9.1, ll. 4065–4069) -/

/-- Index type `J_∞ := Σ i : I, J_i` in `Type v` for a family of `Type v`-indices along
`diagram : DirectedEPDiagram.{v, u, t, w}` (Sec. 9.1, l. 4066). -/
def bilimitApproxIdx (diagram : DirectedEPDiagram.{v, u, t, w})
    (J : diagram.I.carrier → Type v) : Type v :=
  Σ i : diagram.I.carrier, J i

/-- Unfolding characterization of `bilimitApproxIdx`. -/
theorem bilimitApproxIdx_def (diagram : DirectedEPDiagram.{v, u, t, w})
    (J : diagram.I.carrier → Type v) :
    bilimitApproxIdx diagram J = Σ i : diagram.I.carrier, J i :=
  rfl

/-- Family `α_∞ : J_∞ → D_∞` mapping `(i, j)` to `ε_{i, ∞}(α_i(j))` (Sec. 9.1, ll. 4067–4069).
-/
noncomputable def bilimitApproxFam (diagram : DirectedEPDiagram.{v, u, t, w})
    {J : diagram.I.carrier → Type v}
    (α : ∀ i : diagram.I.carrier, J i → (diagram.D i).carrier) :
    bilimitApproxIdx diagram J → (bilimitDCPO diagram).carrier :=
  fun p ↦ (bilimitEmb diagram p.1).toFun (α p.1 p.2)

@[simp] theorem bilimitApproxFam_apply (diagram : DirectedEPDiagram.{v, u, t, w})
    {J : diagram.I.carrier → Type v}
    (α : ∀ i : diagram.I.carrier, J i → (diagram.D i).carrier)
    (p : bilimitApproxIdx diagram J) :
    bilimitApproxFam diagram α p = (bilimitEmb diagram p.1).toFun (α p.1 p.2) :=
  rfl

/-- Package `bilimitApproxFam` of directed families `α i` into an element of
`IndFam.{v} (bilimitDCPO diagram).toPoset.toPreorder` given directedness in `bilimitDCPO`. -/
noncomputable def bilimitIndFam (diagram : DirectedEPDiagram.{v, u, t, w})
    (α : ∀ i : diagram.I.carrier, IndFam.{v} (diagram.D i).toPoset.toPreorder)
    (hdir : IsDirected (bilimitDCPO diagram).toPoset
      (bilimitApproxFam diagram (fun i ↦ (α i).family))) :
    IndFam.{v} (bilimitDCPO diagram).toPoset.toPreorder :=
  IndFam.ofDirected (bilimitApproxFam diagram (fun i ↦ (α i).family)) hdir

@[simp] theorem bilimitIndFam_idx (diagram : DirectedEPDiagram.{v, u, t, w})
    (α : ∀ i : diagram.I.carrier, IndFam.{v} (diagram.D i).toPoset.toPreorder)
    (hdir : IsDirected (bilimitDCPO diagram).toPoset
      (bilimitApproxFam diagram (fun i ↦ (α i).family))) :
    (bilimitIndFam diagram α hdir).idx = Σ i : diagram.I.carrier, (α i).idx :=
  rfl

@[simp] theorem bilimitIndFam_family (diagram : DirectedEPDiagram.{v, u, t, w})
    (α : ∀ i : diagram.I.carrier, IndFam.{v} (diagram.D i).toPoset.toPreorder)
    (hdir : IsDirected (bilimitDCPO diagram).toPoset
      (bilimitApproxFam diagram (fun i ↦ (α i).family)))
    (p : Σ i : diagram.I.carrier, (α i).idx) :
    (bilimitIndFam diagram α hdir).family p =
      (bilimitEmb diagram p.1).toFun ((α p.1).family p.2) :=
  rfl

/-! ### Lemma `\label{infty-family-directed-sup}` and `\label{infty-family-compact}` -/

/-- Canonical embedding `bilimitEmb diagram i` preserves and reflects `WayBelow`. -/
theorem bilimitEmb_wayBelow_iff (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) {x y : (diagram.D i).carrier} :
    WayBelow (diagram.D i) x y ↔
      WayBelow (bilimitDCPO diagram)
        ((bilimitEmb diagram i).toFun x) ((bilimitEmb diagram i).toFun y) :=
  embedding_preserves_and_reflects_wayBelow (bilimitEmb diagram i) (bilimitProj diagram i)
    (fun z ↦ (bilimitEPPair diagram i).section_eq z)
    (fun σ ↦ (bilimitEPPair diagram i).emb_proj_le σ)

/-- Canonical embedding `bilimitEmb diagram i` preserves and reflects compactness. -/
theorem bilimitEmb_isCompact_iff (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) {x : (diagram.D i).carrier} :
    IsCompact (diagram.D i) x ↔
      IsCompact (bilimitDCPO diagram) ((bilimitEmb diagram i).toFun x) :=
  embedding_preserves_and_reflects_compact (bilimitEmb diagram i) (bilimitProj diagram i)
    (fun z ↦ (bilimitEPPair diagram i).section_eq z)
    (fun σ ↦ (bilimitEPPair diagram i).emb_proj_le σ)

/-- Monotonicity step in the proof of `\label{infty-family-directed-sup}` (ll. 4088–4103):
if `i ≤ i'` in `diagram.I`, then `ε_{i', ∞} ∘ α_{i'}` exceeds `ε_{i, ∞} ∘ α_i`. -/
private theorem bilimitApproxFam_exceeds_of_le (diagram : DirectedEPDiagram.{v, u, t, w})
    (σ : (bilimitDCPO diagram).carrier) {J : diagram.I.carrier → Type v}
    (α : ∀ i : diagram.I.carrier, J i → (diagram.D i).carrier)
    (hdir : ∀ i : diagram.I.carrier, IsDirected (diagram.D i).toPoset (α i))
    (hsup : ∀ i : diagram.I.carrier, IsSupremum (diagram.D i).toPoset (α i) (σ.val i))
    (hwb : ∀ (i : diagram.I.carrier) (j : J i), WayBelow (diagram.D i) (α i j) (σ.val i))
    {i i' : diagram.I.carrier} (hii' : diagram.I.Le i i') :
    Exceeds
      (IndFam.ofDirected ((bilimitEmb diagram i).toFun ∘ α i)
        (ScottContinuous.isDirected_image (bilimitEmb diagram i).continuous (hdir i)))
      (IndFam.ofDirected ((bilimitEmb diagram i').toFun ∘ α i')
        (ScottContinuous.isDirected_image (bilimitEmb diagram i').continuous (hdir i'))) := by
  intro j
  have hwb_emb : WayBelow (diagram.D i') ((diagram.emb hii').toFun (α i j))
      ((diagram.emb hii').toFun (σ.val i)) :=
    (embedding_preserves_and_reflects_wayBelow (diagram.emb hii') (diagram.proj hii')
      (fun z ↦ (diagram.epOfLe hii').section_eq z)
      (fun y ↦ (diagram.epOfLe hii').emb_proj_le y)).mp (hwb i j)
  have hle_σ : (diagram.D i').Le ((diagram.emb hii').toFun (σ.val i)) (σ.val i') := by
    rw [← σ.proj_eq hii']
    exact (diagram.epOfLe hii').emb_proj_le (σ.val i')
  have hsup_eq : σ.val i' = (diagram.D i').sup (α i') (hdir i') :=
    isSupremum_unique (diagram.D i').toPoset (hsup i') ((diagram.D i').isSup_sup _ (hdir i'))
  have hle_sup : (diagram.D i').Le ((diagram.emb hii').toFun (σ.val i))
      ((diagram.D i').sup (α i') (hdir i')) := hsup_eq ▸ hle_σ
  rcases hwb_emb.elim (α i') (hdir i') hle_sup with ⟨j', hj'⟩
  refine ⟨j', ?_⟩
  have hcomp := congrArg (fun f ↦ f.toFun (α i j)) (bilimit_emb_comp_emb diagram hii')
  rw [ScottContinuousHom.comp_apply] at hcomp
  change (bilimitDCPO diagram).Le ((bilimitEmb diagram i).toFun (α i j))
    ((bilimitEmb diagram i').toFun (α i' j'))
  rw [← hcomp]
  exact (bilimitEmb diagram i').monotone hj'

/-- Directedness part of Lemma `\label{infty-family-directed-sup}` (ll. 4071–4113) in unbundled
form. -/
theorem bilimitApproxFam_isDirected (diagram : DirectedEPDiagram.{v, u, t, w})
    (σ : (bilimitDCPO diagram).carrier) {J : diagram.I.carrier → Type v}
    (α : ∀ i : diagram.I.carrier, J i → (diagram.D i).carrier)
    (hdir : ∀ i : diagram.I.carrier, IsDirected (diagram.D i).toPoset (α i))
    (hsup : ∀ i : diagram.I.carrier, IsSupremum (diagram.D i).toPoset (α i) (σ.val i))
    (hwb : ∀ (i : diagram.I.carrier) (j : J i), WayBelow (diagram.D i) (α i j) (σ.val i)) :
    IsDirected (bilimitDCPO diagram).toPoset (bilimitApproxFam diagram α) := by
  let β : diagram.I.carrier → IndFam.{v} (bilimitDCPO diagram).toPoset.toPreorder := fun i ↦
    IndFam.ofDirected ((bilimitEmb diagram i).toFun ∘ α i)
      (ScottContinuous.isDirected_image (bilimitEmb diagram i).continuous (hdir i))
  have hdir_β :
      IsDirectedPreorder (indPreorder.{v} (bilimitDCPO diagram).toPoset.toPreorder) β := by
    refine (isDirectedPreorder_iff _).mpr ⟨diagram.directed.down.1, fun i₁ i₂ ↦ ?_⟩
    rcases diagram.directed.down.2 i₁ i₂ with ⟨i, hi₁, hi₂⟩
    exact ⟨i,
      (indPreorder_le_iff (β i₁) (β i)).mpr
        (bilimitApproxFam_exceeds_of_le diagram σ α hdir hsup hwb hi₁),
      (indPreorder_le_iff (β i₂) (β i)).mpr
        (bilimitApproxFam_exceeds_of_le diagram σ α hdir hsup hwb hi₂)⟩
  have hind := indSup_isDirected β hdir_β
  exact (isDirectedPreorder_toPreorder_iff (bilimitDCPO diagram).toPoset).mp hind

/-- Supremum part of Lemma `\label{infty-family-directed-sup}` (ll. 4113–4124) in unbundled form.
-/
theorem bilimitApproxFam_isSupremum (diagram : DirectedEPDiagram.{v, u, t, w})
    (σ : (bilimitDCPO diagram).carrier) {J : diagram.I.carrier → Type v}
    (α : ∀ i : diagram.I.carrier, J i → (diagram.D i).carrier)
    (hdir : ∀ i : diagram.I.carrier, IsDirected (diagram.D i).toPoset (α i))
    (hsup : ∀ i : diagram.I.carrier, IsSupremum (diagram.D i).toPoset (α i) (σ.val i)) :
    IsSupremum (bilimitDCPO diagram).toPoset (bilimitApproxFam diagram α) σ := by
  refine ⟨fun p ↦ ?_, fun τ hτ ↦ ?_⟩
  · refine (bilimitDCPO diagram).le_trans
      ((bilimitEmb diagram p.1).monotone ((hsup p.1).1 p.2)) ?_
    exact (bilimitEPPair diagram p.1).emb_proj_le σ
  · refine (bilimit_sigma_isSup diagram σ).2 τ fun i ↦ ?_
    have hsup_eq : σ.val i = (diagram.D i).sup (α i) (hdir i) :=
      isSupremum_unique (diagram.D i).toPoset (hsup i) ((diagram.D i).isSup_sup _ (hdir i))
    have hsc := (bilimitEmb diagram i).continuous (α i) (hdir i)
    rw [← hsup_eq] at hsc
    exact hsc.2 τ fun j ↦ hτ ⟨i, j⟩

/-- Way-below part of Lemma `\label{infty-family-directed-sup}` (ll. 4126–4132) in unbundled form.
-/
theorem bilimitApproxFam_wayBelow (diagram : DirectedEPDiagram.{v, u, t, w})
    (σ : (bilimitDCPO diagram).carrier) {J : diagram.I.carrier → Type v}
    (α : ∀ i : diagram.I.carrier, J i → (diagram.D i).carrier)
    (hwb : ∀ (i : diagram.I.carrier) (j : J i), WayBelow (diagram.D i) (α i j) (σ.val i))
    (p : bilimitApproxIdx diagram J) :
    WayBelow (bilimitDCPO diagram) (bilimitApproxFam diagram α p) σ :=
  le_wayBelow_le ((bilimitDCPO diagram).le_refl _)
    ((bilimitEmb_wayBelow_iff diagram p.1).mp (hwb p.1 p.2))
    ((bilimitEPPair diagram p.1).emb_proj_le σ)

/-- Lemma `\label{infty-family-directed-sup}` (Sec. 9.1, ll. 4071–4133):
if each `α i : IndFam.{v} (diagram.D i).toPoset.toPreorder` approximates `σ.val i`, then
`bilimitApproxFam diagram (fun i ↦ (α i).family)` is directed and `bilimitIndFam diagram α`
approximates `σ`. -/
theorem bilimitApproxFam_directed_approximates (diagram : DirectedEPDiagram.{v, u, t, w})
    (σ : (bilimitDCPO diagram).carrier)
    (α : ∀ i : diagram.I.carrier, IndFam.{v} (diagram.D i).toPoset.toPreorder)
    (happrox : ∀ i : diagram.I.carrier, Approximates (diagram.D i) (σ.val i) (α i)) :
    IsDirected (bilimitDCPO diagram).toPoset
      (bilimitApproxFam diagram (fun i ↦ (α i).family)) ∧
    ∀ hdir : IsDirected (bilimitDCPO diagram).toPoset
        (bilimitApproxFam diagram (fun i ↦ (α i).family)),
      Approximates (bilimitDCPO diagram) σ (bilimitIndFam diagram α hdir) := by
  have hdir : IsDirected (bilimitDCPO diagram).toPoset
      (bilimitApproxFam diagram (fun i ↦ (α i).family)) :=
    bilimitApproxFam_isDirected diagram σ (fun i ↦ (α i).family)
      (fun i ↦ (α i).isDirected)
      (fun i ↦ (happrox i).sup_eq ▸ indSupMap_isSupremum (diagram.D i) (α i))
      (fun i j ↦ (happrox i).wayBelow j)
  refine ⟨hdir, fun hdir' ↦ ⟨?_, fun p ↦ ?_⟩⟩
  · have hsup := bilimitApproxFam_isSupremum diagram σ (fun i ↦ (α i).family)
      (fun i ↦ (α i).isDirected)
      (fun i ↦ (happrox i).sup_eq ▸ indSupMap_isSupremum (diagram.D i) (α i))
    exact isSupremum_unique (bilimitDCPO diagram).toPoset
      (indSupMap_isSupremum (bilimitDCPO diagram) (bilimitIndFam diagram α hdir')) hsup
  · exact bilimitApproxFam_wayBelow diagram σ (fun i ↦ (α i).family)
      (fun i j ↦ (happrox i).wayBelow j) p

/-- Lemma `\label{infty-family-compact}` (Sec. 9.1, ll. 4135–4143):
if `α i j` is compact in `diagram.D i` for all `i` and `j`, then every value of
`bilimitApproxFam diagram α` is compact in `bilimitDCPO diagram`. -/
theorem bilimitApproxFam_isCompact (diagram : DirectedEPDiagram.{v, u, t, w})
    {J : diagram.I.carrier → Type v}
    (α : ∀ i : diagram.I.carrier, J i → (diagram.D i).carrier)
    (hcomp : ∀ (i : diagram.I.carrier) (j : J i), IsCompact (diagram.D i) (α i j))
    (p : bilimitApproxIdx diagram J) :
    IsCompact (bilimitDCPO diagram) (bilimitApproxFam diagram α p) :=
  (bilimitEmb_isCompact_iff diagram p.1).mp (hcomp p.1 p.2)

/-! ### Theorems `\label{structurally-continuous-bilimit}` and `\label{bilimit-has-small-basis}` -/

/-- Theorem `\label{structurally-continuous-bilimit}` (Sec. 9.1, ll. 4145–4157), continuity part:
continuity data on each `diagram.D i` induces continuity data on `bilimitDCPO diagram`. -/
noncomputable def bilimitDCPO_continuityData (diagram : DirectedEPDiagram.{v, u, t, w})
    (C : ∀ i : diagram.I.carrier, ContinuityData (diagram.D i)) :
    ContinuityData (bilimitDCPO diagram) := fun σ ↦
  let α : ∀ i : diagram.I.carrier, IndFam.{v} (diagram.D i).toPoset.toPreorder :=
    fun i ↦ (C i).approxFam (σ.val i)
  let h := bilimitApproxFam_directed_approximates diagram σ α
    (fun i ↦ (C i).approximates (σ.val i))
  ⟨bilimitIndFam diagram α h.1, PLift.up (h.2 h.1)⟩

/-- Theorem `\label{structurally-continuous-bilimit}` (Sec. 9.1, ll. 4145–4157), algebraicity part:
algebraicity data on each `diagram.D i` induces algebraicity data on `bilimitDCPO diagram`. -/
noncomputable def bilimitDCPO_algebraicityData (diagram : DirectedEPDiagram.{v, u, t, w})
    (A : ∀ i : diagram.I.carrier, AlgebraicityData (diagram.D i)) :
    AlgebraicityData (bilimitDCPO diagram) := fun σ ↦
  let α : ∀ i : diagram.I.carrier, IndFam.{v} (diagram.D i).toPoset.toPreorder :=
    fun i ↦ (A i).approxFam (σ.val i)
  let h := bilimitApproxFam_directed_approximates diagram σ α
    (fun i ↦ (algebraicData_to_continuityData (A i)).approximates (σ.val i))
  ⟨bilimitIndFam diagram α h.1,
   PLift.up ⟨(h.2 h.1).sup_eq,
     fun p ↦ bilimitApproxFam_isCompact diagram (fun i ↦ (α i).family)
       (fun i j ↦ (A i).isCompact (σ.val i) j) p⟩⟩

/-- Theorem `\label{bilimit-has-small-basis}` (Sec. 9.1, ll. 4164–4219), small-basis part:
if each `diagram.D i` has a small basis `β i`, then `(i, b) ↦ ε_{i, ∞}(β_i(b))` is a small
basis for `bilimitDCPO diagram`. -/
noncomputable def bilimitDCPO_smallBasis (diagram : DirectedEPDiagram.{v, u, t, w})
    (β : ∀ i : diagram.I.carrier, SmallBasis (diagram.D i)) :
    SmallBasis (bilimitDCPO diagram) :=
  let B_inf : Type v := Σ i : diagram.I.carrier, (β i).idx
  let β_inf : B_inf → (bilimitDCPO diagram).carrier :=
    fun p ↦ (bilimitEmb diagram p.1).toFun ((β p.1).toFun p.2)
  let hloc : LocalSmall.{v, max u v w, max u t} (bilimitDCPO diagram) :=
    locally_small_bilimit diagram (fun i ↦ (β i).toLocalSmall)
  let C : ContinuityData (bilimitDCPO diagram) :=
    bilimitDCPO_continuityData diagram (fun i ↦ (β i).toContinuityData)
  let hwb : WayBelowSmall (bilimitDCPO diagram) :=
    localSmall_to_wayBelowSmall_of_continuityData C hloc
  have hsub : ∀ σ : (bilimitDCPO diagram).carrier,
      IsDirected (bilimitDCPO diagram).toPoset
        (fun p : (Σ b : B_inf, PLift (WayBelow (bilimitDCPO diagram) (β_inf b) σ)) ↦
          β_inf p.1) ∧
      IsSupremum (bilimitDCPO diagram).toPoset
        (fun p : (Σ b : B_inf, PLift (WayBelow (bilimitDCPO diagram) (β_inf b) σ)) ↦
          β_inf p.1) σ := by
    intro σ
    let α : ∀ i : diagram.I.carrier, IndFam.{v} (diagram.D i).toPoset.toPreorder :=
      fun i ↦ (β i).approxFam (σ.val i)
    let ι : (Σ i : diagram.I.carrier, (α i).idx) →
        Σ p : B_inf, PLift (WayBelow (bilimitDCPO diagram) (β_inf p) σ) :=
      fun ⟨i, ⟨b, ⟨hb⟩⟩⟩ ↦ ⟨⟨i, b⟩, PLift.up (bilimitApproxFam_wayBelow diagram σ
        (fun j ↦ (β j).ddsetFam (σ.val j)) (fun j p ↦ p.2.down) ⟨i, ⟨b, PLift.up hb⟩⟩)⟩
    have happrox := bilimitApproxFam_directed_approximates diagram σ α
      (fun i ↦ (β i).approximates (σ.val i))
    have hsup : IsSupremum (bilimitDCPO diagram).toPoset
        (fun q ↦ β_inf (ι q).1) σ := by
      have hsup_ind :=
        indSupMap_isSupremum (bilimitDCPO diagram) (bilimitIndFam diagram α happrox.1)
      rw [(happrox.2 happrox.1).sup_eq] at hsup_ind
      exact hsup_ind
    exact subbasis_lemma σ β_inf ι happrox.1 hsup
  { idx := B_inf
    toFun := β_inf
    directed' := fun σ ↦ PLift.up (hsub σ).1
    isSup' := fun σ ↦ PLift.up (hsub σ).2
    wayBelowSmall := fun σ p ↦ hwb (β_inf p) σ }

@[simp] theorem bilimitDCPO_smallBasis_idx (diagram : DirectedEPDiagram.{v, u, t, w})
    (β : ∀ i : diagram.I.carrier, SmallBasis (diagram.D i)) :
    (bilimitDCPO_smallBasis diagram β).idx = Σ i : diagram.I.carrier, (β i).idx :=
  rfl

@[simp] theorem bilimitDCPO_smallBasis_apply (diagram : DirectedEPDiagram.{v, u, t, w})
    (β : ∀ i : diagram.I.carrier, SmallBasis (diagram.D i))
    (p : Σ i : diagram.I.carrier, (β i).idx) :
    (bilimitDCPO_smallBasis diagram β).toFun p =
      (bilimitEmb diagram p.1).toFun ((β p.1).toFun p.2) :=
  rfl

/-- Theorem `\label{bilimit-has-small-basis}` (Sec. 9.1, ll. 4172–4226), small-compact-basis
part: if each `diagram.D i` has a small compact basis `κ i`, then `(i, b) ↦ ε_{i, ∞}(κ_i(b))` is
a small compact basis for `bilimitDCPO diagram`. -/
noncomputable def bilimitDCPO_smallCompactBasis (diagram : DirectedEPDiagram.{v, u, t, w})
    (κ : ∀ i : diagram.I.carrier, SmallCompactBasis (diagram.D i)) :
    SmallCompactBasis (bilimitDCPO diagram) :=
  (bilimitDCPO_smallBasis diagram (fun i ↦ (κ i).toSmallBasis)).toSmallCompactBasis
    (fun p ↦ (bilimitEmb_isCompact_iff diagram p.1).mp ((κ p.1).isCompact p.2))

@[simp] theorem bilimitDCPO_smallCompactBasis_idx (diagram : DirectedEPDiagram.{v, u, t, w})
    (κ : ∀ i : diagram.I.carrier, SmallCompactBasis (diagram.D i)) :
    (bilimitDCPO_smallCompactBasis diagram κ).idx = Σ i : diagram.I.carrier, (κ i).idx :=
  rfl

@[simp] theorem bilimitDCPO_smallCompactBasis_apply (diagram : DirectedEPDiagram.{v, u, t, w})
    (κ : ∀ i : diagram.I.carrier, SmallCompactBasis (diagram.D i))
    (p : Σ i : diagram.I.carrier, (κ i).idx) :
    (bilimitDCPO_smallCompactBasis diagram κ).toFun p =
      (bilimitEmb diagram p.1).toFun ((κ p.1).toFun p.2) :=
  rfl

/-! ### Concrete non-vacuity benchmarks -/

/-- Concrete embedding-projection pair from `omegaDCPO.{0}` to `powersetDCPO.{0, 0} TwoU.{0}`
sending `P ↦ (b ↦ if b = TwoU.zero then P else 0)` and `A ↦ A(TwoU.zero)`. -/
noncomputable def omegaToPowersetTwoEP :
    EPPair omegaDCPO.{0}.toDCPO (powersetDCPO.{0, 0} TwoU.{0}).toDCPO where
  embedding :=
    { toFun := fun P b ↦ match b with | (false, _) => P | (true, _) => Omega.zero.{0}
      continuous' := PLift.up (fun α hdir ↦ by
        have hsup : omegaDCPO.{0}.toDCPO.sup α hdir = Omega.exists α :=
          isSupremum_unique _ (omegaDCPO.{0}.toDCPO.isSup_sup α hdir) (omegaDCPO_hasAllSups α)
        rw [hsup]
        refine ⟨fun i ↦ (powersetDCPO_le_iff _ _).mpr fun b hb ↦ ?_,
          fun B hB ↦ (powersetDCPO_le_iff _ _).mpr fun b hb ↦ ?_⟩
        · rcases TwoU.eq_zero_or_one b with rfl | rfl
          · exact (Omega.holds_exists α).mpr ⟨i, hb⟩
          · exact False.elim (Omega.holds_zero hb)
        · rcases TwoU.eq_zero_or_one b with rfl | rfl
          · rcases (Omega.holds_exists α).mp hb with ⟨i, hi⟩
            exact (powersetDCPO_le_iff _ _).mp (hB i) TwoU.zero hi
          · exact False.elim (Omega.holds_zero hb)) }
  projection :=
    { toFun := fun A ↦ A.eval TwoU.zero
      continuous' := PLift.up (fun α hdir ↦ by
        have hsup : (powersetDCPO.{0, 0} TwoU.{0}).toDCPO.sup α hdir = Powerset.iUnion α :=
          isSupremum_unique _ ((powersetDCPO.{0, 0} TwoU.{0}).toDCPO.isSup_sup α hdir)
            (powersetDCPO_hasAllSups α)
        rw [hsup]
        refine ⟨fun i ↦ (omegaDCPO_le_iff _ _).mpr fun h ↦
            (Powerset.mem_iUnion α TwoU.zero).mpr ⟨i, h⟩,
          fun Q hQ ↦ (omegaDCPO_le_iff _ _).mpr fun h ↦ ?_⟩
        rcases (Powerset.mem_iUnion α TwoU.zero).mp h with ⟨i, hi⟩
        exact (omegaDCPO_le_iff _ _).mp (hQ i) hi) }
  sectionSpec _ := PLift.up rfl
  deflationSpec := PLift.up (fun A ↦ (powersetDCPO_le_iff _ _).mpr fun b hb ↦ by
    rcases TwoU.eq_zero_or_one b with rfl | rfl
    · exact hb
    · exact False.elim (Omega.holds_zero hb))

/-- `twoPoset.toPreorder` is a directed index preorder. -/
theorem twoPoset_isDirected : IsDirectedIndexPreorder twoPoset.toPreorder :=
  ⟨⟨false⟩, fun a b ↦ ⟨true,
    (twoPoset_le_iff a true).mpr fun _ ↦ rfl,
    (twoPoset_le_iff b true).mpr fun _ ↦ rfl⟩⟩

/-- Stages of the binary diagram (`false ↦ omegaDCPO.{0}`, `true ↦ powersetDCPO.{0, 0} TwoU.{0}`).
-/
noncomputable def twoPosetStage : Bool → DCPO.{0, 1, 0}
  | false => omegaDCPO.{0}.toDCPO
  | true => (powersetDCPO.{0, 0} TwoU.{0}).toDCPO

/-- Transition ep-pairs for `omegaToPowersetTwoDiagram`. -/
noncomputable def twoPosetEP :
    ∀ {a b : Bool}, twoPoset.toPreorder.LeWitness a b →
      EPPair (twoPosetStage a) (twoPosetStage b)
  | false, false, _ => EPPair.id (twoPosetStage false)
  | true, true, _ => EPPair.id (twoPosetStage true)
  | false, true, _ => omegaToPowersetTwoEP
  | true, false, h =>
    False.elim (Bool.false_ne_true ((twoPoset_le_iff true false).mp (Omega.holdsOfWitness h) rfl))

theorem twoPosetEP_id :
    ∀ {a : Bool} (haa : twoPoset.toPreorder.LeWitness a a),
      twoPosetEP haa = EPPair.id (twoPosetStage a)
  | false, _ => rfl
  | true, _ => rfl

theorem twoPosetEP_comp :
    ∀ {a b c : Bool} (hab : twoPoset.toPreorder.LeWitness a b)
      (hbc : twoPoset.toPreorder.LeWitness b c)
      (hac : twoPoset.toPreorder.LeWitness a c),
      twoPosetEP hac = (twoPosetEP hbc).comp (twoPosetEP hab)
  | false, false, false, _, _, _ => (EPPair.id_comp _).symm
  | false, false, true, _, _, _ => (EPPair.comp_id _).symm
  | false, true, true, _, _, _ => (EPPair.id_comp _).symm
  | true, true, true, _, _, _ => (EPPair.id_comp _).symm
  | false, true, false, _, hbc, _ =>
    False.elim (Bool.false_ne_true ((twoPoset_le_iff true false).mp (Omega.holdsOfWitness hbc) rfl))
  | true, false, _, hab, _, _ =>
    False.elim (Bool.false_ne_true ((twoPoset_le_iff true false).mp (Omega.holdsOfWitness hab) rfl))
  | true, true, false, _, _, hac =>
    False.elim (Bool.false_ne_true ((twoPoset_le_iff true false).mp (Omega.holdsOfWitness hac) rfl))

/-- Concrete non-constant binary ep-diagram from `omegaDCPO.{0}` to
`powersetDCPO.{0, 0} TwoU.{0}` over `twoPoset`. -/
noncomputable def omegaToPowersetTwoDiagram : DirectedEPDiagram.{0, 1, 0, 0} where
  I := twoPoset.toPreorder
  directed := PLift.up twoPoset_isDirected
  D := twoPosetStage
  ep := fun h ↦ twoPosetEP h
  epId := fun h ↦ PLift.up (twoPosetEP_id h)
  epComp := fun hab hbc hac ↦ PLift.up (twoPosetEP_comp hab hbc hac)

/-- Concrete `SmallCompactBasis` on `bilimitDCPO omegaToPowersetTwoDiagram`. -/
noncomputable def omegaToPowersetTwo_smallCompactBasis :
    SmallCompactBasis (bilimitDCPO omegaToPowersetTwoDiagram) :=
  bilimitDCPO_smallCompactBasis omegaToPowersetTwoDiagram fun a ↦
    match a with
    | false => omegaDCPO_smallCompactBasis.{0}
    | true => powersetDCPO_smallCompactBasis TwoU.{0}

/-- Concrete `SmallBasis` on `bilimitDCPO omegaToPowersetTwoDiagram`. -/
noncomputable def omegaToPowersetTwo_smallBasis :
    SmallBasis (bilimitDCPO omegaToPowersetTwoDiagram) :=
  bilimitDCPO_smallBasis omegaToPowersetTwoDiagram fun a ↦
    match a with
    | false => omegaDCPO_smallCompactBasis.{0}.toSmallBasis
    | true => (powersetDCPO_smallCompactBasis TwoU.{0}).toSmallBasis

/-- Concrete `AlgebraicityData` on `bilimitDCPO omegaToPowersetTwoDiagram`. -/
noncomputable def omegaToPowersetTwo_algebraicityData :
    AlgebraicityData (bilimitDCPO omegaToPowersetTwoDiagram) :=
  bilimitDCPO_algebraicityData omegaToPowersetTwoDiagram fun a ↦
    match a with
    | false => omegaDCPO_algebraicityData.{0}
    | true => (powersetDCPO_smallCompactBasis TwoU.{0}).toAlgebraicityData

/-- Concrete `ContinuityData` on `bilimitDCPO omegaToPowersetTwoDiagram`. -/
noncomputable def omegaToPowersetTwo_continuityData :
    ContinuityData (bilimitDCPO omegaToPowersetTwoDiagram) :=
  bilimitDCPO_continuityData omegaToPowersetTwoDiagram fun a ↦
    match a with
    | false => omegaDCPO_continuityData.{0}
    | true => (powersetDCPO_smallCompactBasis TwoU.{0}).toSmallBasis.toContinuityData

/-- Non-vacuity benchmark on `omegaToPowersetTwoDiagram`: exhibits two distinct compact elements
`e₀` and `e₁` (in the image of `omegaToPowersetTwo_smallCompactBasis`, with a `smallBasis` witness
way below `e₁`, approximated by `omegaToPowersetTwo_algebraicityData` and
`omegaToPowersetTwo_continuityData`) with `WayBelow (bilimitDCPO omegaToPowersetTwoDiagram) e₀ e₁`.
-/
theorem omegaToPowersetTwo_nontrivial_wayBelow :
    ∃ (e₀ e₁ : (bilimitDCPO omegaToPowersetTwoDiagram).carrier),
      e₀ ≠ e₁ ∧
      WayBelow (bilimitDCPO omegaToPowersetTwoDiagram) e₀ e₁ ∧
      IsCompact (bilimitDCPO omegaToPowersetTwoDiagram) e₀ ∧
      IsCompact (bilimitDCPO omegaToPowersetTwoDiagram) e₁ ∧
      (∃ p₀ : omegaToPowersetTwo_smallCompactBasis.idx,
        omegaToPowersetTwo_smallCompactBasis.toFun p₀ = e₀) ∧
      (∃ p₁ : omegaToPowersetTwo_smallCompactBasis.idx,
        omegaToPowersetTwo_smallCompactBasis.toFun p₁ = e₁) ∧
      (∃ q₁ : omegaToPowersetTwo_smallBasis.idx,
        WayBelow (bilimitDCPO omegaToPowersetTwoDiagram)
          (omegaToPowersetTwo_smallBasis.toFun q₁) e₁) ∧
      indSupMap (bilimitDCPO omegaToPowersetTwoDiagram)
        (omegaToPowersetTwo_algebraicityData.approxFam e₁) = e₁ ∧
      Approximates (bilimitDCPO omegaToPowersetTwoDiagram) e₀
        (omegaToPowersetTwo_continuityData.approxFam e₀) := by
  let e₀ : (bilimitDCPO omegaToPowersetTwoDiagram).carrier :=
    (bilimitEmb omegaToPowersetTwoDiagram false).toFun Omega.one.{0}
  let s₁ : Powerset.{0, 0} TwoU.{0} :=
    Powerset.union (Powerset.singleton TwoU.zero) (Powerset.singleton TwoU.one)
  let e₁ : (bilimitDCPO omegaToPowersetTwoDiagram).carrier :=
    (bilimitEmb omegaToPowersetTwoDiagram true).toFun s₁
  have hc₀ : IsCompact (bilimitDCPO omegaToPowersetTwoDiagram) e₀ :=
    (bilimitEmb_isCompact_iff omegaToPowersetTwoDiagram false).mp omega_one_isCompact
  have hc₁ : IsCompact (bilimitDCPO omegaToPowersetTwoDiagram) e₁ :=
    (bilimitEmb_isCompact_iff omegaToPowersetTwoDiagram true).mp
      (isCompact_powerset_iff_kuratowskiFinite s₁ |>.mpr
        (kuratowskiFinite_union (kuratowskiFinite_singleton TwoU.zero)
          (kuratowskiFinite_singleton TwoU.one)))
  have hft : omegaToPowersetTwoDiagram.I.Le false true :=
    (twoPoset_le_iff false true).mpr fun _ ↦ rfl
  have hle : (bilimitDCPO omegaToPowersetTwoDiagram).Le e₀ e₁ := by
    have hcomp := congrArg (fun f ↦ f.toFun Omega.one.{0})
      (bilimit_emb_comp_emb omegaToPowersetTwoDiagram hft)
    change (bilimitEmb omegaToPowersetTwoDiagram true).toFun
        ((omegaToPowersetTwoDiagram.emb hft).toFun Omega.one.{0}) =
      (bilimitEmb omegaToPowersetTwoDiagram false).toFun Omega.one.{0} at hcomp
    change (bilimitDCPO omegaToPowersetTwoDiagram).Le
      ((bilimitEmb omegaToPowersetTwoDiagram false).toFun Omega.one.{0}) e₁
    rw [← hcomp]
    refine (bilimitEmb omegaToPowersetTwoDiagram true).monotone ?_
    refine (powersetDCPO_le_iff _ _).mpr fun b hb ↦ ?_
    rcases TwoU.eq_zero_or_one b with rfl | rfl
    · exact (Powerset.mem_union _ _ TwoU.zero).mpr
        (Or.inl ((Powerset.mem_singleton _ _).mpr rfl))
    · exact False.elim (Omega.holds_zero hb)
  have hne : e₀ ≠ e₁ := by
    intro heq
    have hval : e₀.val true = e₁.val true := congrArg (fun σ ↦ σ.val true) heq
    have h1 : e₀.val true = (omegaToPowersetTwoDiagram.emb hft).toFun Omega.one.{0} :=
      bilimitEmb_apply_val_of_le omegaToPowersetTwoDiagram hft Omega.one.{0}
    have h2 : e₁.val true = s₁ :=
      bilimitEmb_apply_val_self omegaToPowersetTwoDiagram true s₁
    have hmem : (s₁.eval TwoU.one).Holds :=
      (Powerset.mem_union _ _ TwoU.one).mpr (Or.inr ((Powerset.mem_singleton _ _).mpr rfl))
    have hmem' :
        ((omegaToPowersetTwoDiagram.emb hft).toFun Omega.one.{0} |>.eval TwoU.one).Holds :=
      (h1.symm.trans (hval.trans h2)) ▸ hmem
    exact Omega.holds_zero hmem'
  have hwb : WayBelow (bilimitDCPO omegaToPowersetTwoDiagram) e₀ e₁ :=
    (isCompact_wayBelow_iff_le hc₀).mpr hle
  have hex₀ : ∃ p₀ : omegaToPowersetTwo_smallCompactBasis.idx,
      omegaToPowersetTwo_smallCompactBasis.toFun p₀ = e₀ :=
    ⟨⟨false, TwoU.one⟩, rfl⟩
  have hex₁ : ∃ p₁ : omegaToPowersetTwo_smallCompactBasis.idx,
      omegaToPowersetTwo_smallCompactBasis.toFun p₁ = e₁ :=
    omegaToPowersetTwo_smallCompactBasis.exists_eq_of_isCompact hc₁
  rcases (omegaToPowersetTwo_smallBasis.wayBelow_iff e₀ e₁).mp hwb with ⟨q₁, hq₁, _⟩
  exact ⟨e₀, e₁, hne, hwb, hc₀, hc₁, hex₀, hex₁, ⟨q₁, hq₁⟩,
    omegaToPowersetTwo_algebraicityData.sup_eq e₁,
    omegaToPowersetTwo_continuityData.approximates e₀⟩

end
end Papers.arxiv_2407_06956
