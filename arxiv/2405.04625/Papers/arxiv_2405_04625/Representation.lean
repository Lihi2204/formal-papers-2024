module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, "On Geometric
   Implications", arXiv:2405.04625 (arXiv:2405.04625v1), https://arxiv.org/abs/2405.04625, DOI:
   https://doi.org/10.1007/s11225-023-10094-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04625.KNFrames
public import Papers.arxiv_2405_04625.Preliminaries

/-!
# Locale, KN-Space, and Full KN-Frame Representation Theorems for Strong Algebras

This module formalizes the Yoneda-style ideal-locale embedding, topological Kripke–neighbourhood
spaces (`Order.KNSpace`), the Priestley spectral representation of arbitrary (and open) strong
algebras in KN-spaces, and the deduced representation of arbitrary strong algebras in full
KN-frames (`arXiv:2405.04625v1`) under standard Lean axioms:

1. **Locale representation**: sequence-indexed function lattice `Order.RepFuncAlgebra A`, shift
   `Order.repShift`, ideal locale `Order.RepLocale A`, join-preserving operator `Order.repNabla`
   with right adjoint `Order.repDelta`, monotone operator `SA.repOpF`, transferred Heyting strong
   algebra `SA.repLocaleStrongAlgebra`, strong algebra embedding `SA.repLocaleEmbedding`, openness
   preservation/reflection, and Heyting-transfer realization over a locale.
2. **Kripke–neighbourhood spaces (`Order.KNSpace`)**: KN-frames over compact Priestley spaces whose
   admissible sets are the clopen subsets, constructor `Order.KNSpace.mkOfClopen`, and clopen-upset
   order isomorphism `Order.KNSpace.upsetEquivClopenUpperSet`.
3. **KN-space and full KN-frame representations**: Priestley-spectrum `KNSpace` construction
   `Order.localeRepKNSpace` for any locale strong algebra with adjunction-like pair `(nabla, F)`,
   composed with `SA.repLocaleEmbedding` and `Order.KNFrame.toFullEmbedding` to represent every
   strong algebra in a `KNSpace` (preserving openness) and in a full `KNFrame` in the same
   universe, instantiated on `TopologicalSpace.Opens ℝ`.

## Main declarations

- `Order.RepFuncAlgebra`, `Order.repShift`, `Order.repConst`, `Order.RepLocale`,
  `Order.repLocaleEmbed`, `Order.repNabla`, `Order.repNabla_sSup`, `Order.repDelta`,
  `Order.galoisConnection_repNabla_repDelta`, `Order.StrongAlgebra.repOpF`,
  `Order.StrongAlgebra.repLocaleStrongAlgebra`, `Order.StrongAlgebra.repLocaleEmbedding`,
  `Order.StrongAlgebra.exists_locale_representation`,
  `Order.StrongAlgebra.exists_locale_heyting_transfer_embedding`.
- `Order.KNSpace`, `Order.KNSpace.mkOfClopen`, `Order.KNSpace.upsetEquivClopenUpperSet`,
  `Order.KNSpace.strongAlgebra`, `Order.KNSpace.IsOpen`, `Order.KNSpace.IsClosed`.
- `Order.localeRepRel`, `Order.localeRepNbhd`, `Order.localeRepImpNabla`,
  `Order.diamondRel_localeRepRel_basicOpen_inter_compl`, `Order.localeRepKNSpace`,
  `Order.localeRepKNSpaceEmbedding`, `Order.isOpen_localeRepKNSpace_iff`.
- `Order.RepSpectrum`, `Order.StrongAlgebra.repKNSpace`, `Order.StrongAlgebra.repKNSpaceEmbedding`,
  `Order.StrongAlgebra.isOpen_repKNSpace_iff`, `Order.StrongAlgebra.exists_knSpace_representation`,
  `Order.StrongAlgebra.repFullKNFrame`, `Order.StrongAlgebra.isFull_repFullKNFrame`,
  `Order.StrongAlgebra.repFullKNFrameEmbedding`,
  `Order.StrongAlgebra.exists_full_knFrame_representation`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.04625v1`):

- Section 1, Example 1.3 (`\label{ExampleOfImplications}`, line 92):
  `Order.StrongAlgebra.exists_locale_heyting_transfer_embedding`.
- Section 5, Lemma 5.1 (`\label{RepresentationLemma}`, lines 499–517):
  `Order.RepFuncAlgebra`, `Order.repShift`, `Order.repConst`, `Order.RepLocale`,
  `Order.repLocaleEmbed`, `Order.repNabla`, `Order.repNabla_sSup`, `Order.repDelta`,
  `Order.StrongAlgebra.repOpF`, `Order.StrongAlgebra.repLocaleStrongAlgebra`,
  `Order.StrongAlgebra.repNabla_inf_repOpF_le_iff`, `Order.StrongAlgebra.repLocaleEmbedding`,
  `Order.StrongAlgebra.isOpen_repLocaleStrongAlgebra_of_isOpen`,
  `Order.StrongAlgebra.exists_locale_representation`.
- Section 5, Definition 5.2 (`main.tex` lines 519–531):
  `Order.KNSpace`, `Order.KNSpace.mkOfClopen`, `Order.KNSpace.upsetEquivClopenUpperSet`.
- Section 5, Theorem 5.3 (`\label{RepTheorem}`, lines 533–547):
  `Order.localeRepRel`, `Order.localeRepNbhd`, `Order.localeRepImpNabla`,
  `Order.diamondRel_localeRepRel_basicOpen_inter_compl`, `Order.localeRepKNSpace`,
  `Order.localeRepKNSpaceEmbedding`, `Order.isOpen_localeRepKNSpace_of_isOpen`,
  `Order.StrongAlgebra.repKNSpace`, `Order.StrongAlgebra.repKNSpaceEmbedding`,
  `Order.StrongAlgebra.isOpen_repKNSpace_of_isOpen`,
  `Order.StrongAlgebra.exists_knSpace_representation`.
- Section 5, Corollary 5.4 (`main.tex` lines 549–554):
  `Order.StrongAlgebra.repFullKNFrame`, `Order.StrongAlgebra.isFull_repFullKNFrame`,
  `Order.StrongAlgebra.repFullKNFrameEmbedding`,
  `Order.StrongAlgebra.exists_full_knFrame_representation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04625
namespace Order

universe u

/-! ### Reflection of Openness and Closedness along Strong Algebra Embeddings -/

namespace StrongAlgebraEmbedding
section Reflect
variable {A B : Type*} [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]
  {SA : StrongAlgebra A} {SB : StrongAlgebra B}

/-- Any strong algebra embedding reflects openness from its codomain to its domain. -/
theorem isOpen_of_isOpen (e : StrongAlgebraEmbedding SA SB) (hSB : SB.IsOpen) : SA.IsOpen := by
  rw [SA.isOpen_iff_le_imp_inf]; intro a b
  rw [← e.map_le_map_iff, e.map_imp, map_inf]; exact (SB.isOpen_iff_le_imp_inf.mp hSB) (e a) (e b)

/-- Any strong algebra embedding reflects closedness from its codomain to its domain. -/
theorem isClosed_of_isClosed (e : StrongAlgebraEmbedding SA SB) (hSB : SB.IsClosed) :
    SA.IsClosed := by
  rw [SA.isClosed_iff_imp_sup_sup_eq_top]; intro a b
  rw [← e.map_eq_map_iff, map_sup, e.map_imp, map_sup, map_top]
  exact (SB.isClosed_iff_imp_sup_sup_eq_top.mp hSB) (e a) (e b)
end Reflect
end StrongAlgebraEmbedding

/-! ### Sequence-Indexed Function Lattice and Ideal Locale Representation -/

/-- The lattice $\mathcal{B} = A^{\mathbb{N}} \to A$ of functions from countable sequences in `A`
to `A`, ordered pointwise. -/
abbrev RepFuncAlgebra (A : Type u) : Type u := (ℕ → A) → A

/-- The ideal locale $\mathcal{H} = \mathrm{Ideal}(A^{\mathbb{N}} \to A)$ over
`RepFuncAlgebra A`. -/
abbrev RepLocale (A : Type u) [LE A] : Type u :=
  _root_.Order.Ideal (RepFuncAlgebra A)

section RepFuncOps
variable {A : Type u}

/-- Shift endomorphism $s(f)(\{x_n\}_{n \ge 0}) = f(\{x_{n+1}\}_{n \ge 0})$ on
`RepFuncAlgebra A`. -/
def repShift (f : RepFuncAlgebra A) : RepFuncAlgebra A := fun xs ↦ f (fun n ↦ xs (n + 1))
/-- Definitional equality for `Order.repShift`. -/
theorem repShift_def (f : RepFuncAlgebra A) : repShift f = fun xs ↦ f (fun n ↦ xs (n + 1)) := by rfl
/-- Pointwise evaluation of `Order.repShift`. -/
@[simp, grind =] theorem repShift_apply (f : RepFuncAlgebra A) (xs : ℕ → A) :
    repShift f xs = f (fun n ↦ xs (n + 1)) := by rfl

/-- Constant-function map $c_a(\{x_n\}_{n \ge 0}) = a$ into `RepFuncAlgebra A`. -/
def repConst (a : A) : RepFuncAlgebra A := fun _ ↦ a
/-- Definitional equality for `Order.repConst`. -/
theorem repConst_def (a : A) : repConst a = fun _ ↦ a := by rfl
/-- Pointwise evaluation of `Order.repConst`. -/
@[simp, grind =] theorem repConst_apply (a : A) (xs : ℕ → A) : repConst a xs = a := by rfl
/-- Shifting a constant function leaves it unchanged. -/
@[simp, grind =] theorem repShift_repConst (a : A) : repShift (repConst a) = repConst a := by
  ext xs; simp
end RepFuncOps

section RepFuncLattice
variable {A : Type u} [DistribLattice A]

/-- Principal-ideal map $i(a) = \{f \in \mathcal{B} \mid f \le c_a\}$ into `RepLocale A`. -/
def repLocaleEmbed (a : A) : RepLocale A := _root_.Order.Ideal.principal (repConst a)
/-- Definitional equality for `Order.repLocaleEmbed`. -/
theorem repLocaleEmbed_def (a : A) :
    repLocaleEmbed a = _root_.Order.Ideal.principal (repConst a) := by rfl
/-- Membership characterization for `Order.repLocaleEmbed a`. -/
@[simp, grind =] theorem mem_repLocaleEmbed_iff {a : A} {f : RepFuncAlgebra A} :
    f ∈ repLocaleEmbed a ↔ f ≤ repConst a := by exact _root_.Order.Ideal.mem_principal
/-- `Order.repLocaleEmbed` preserves and reflects the lattice order. -/
@[simp, grind =] theorem repLocaleEmbed_le_iff {a b : A} :
    repLocaleEmbed a ≤ repLocaleEmbed b ↔ a ≤ b := by
  rw [repLocaleEmbed_def, repLocaleEmbed_def, _root_.Order.Ideal.principal_le_iff,
    _root_.Order.Ideal.mem_principal]
  exact ⟨fun h ↦ by simpa using h (fun _ ↦ a), fun hab _ ↦ hab⟩
/-- `Order.repLocaleEmbed` preserves binary meets. -/
@[simp, grind =] theorem repLocaleEmbed_inf (a b : A) :
    repLocaleEmbed (a ⊓ b) = repLocaleEmbed a ⊓ repLocaleEmbed b := by
  ext f; change f ∈ repLocaleEmbed (a ⊓ b) ↔ f ∈ repLocaleEmbed a ∧ f ∈ repLocaleEmbed b
  simp only [mem_repLocaleEmbed_iff]
  exact ⟨fun h ↦ ⟨fun xs ↦ (h xs).trans inf_le_left, fun xs ↦ (h xs).trans inf_le_right⟩,
    fun ⟨ha, hb⟩ xs ↦ le_inf (ha xs) (hb xs)⟩

variable [BoundedOrder A]

private lemma repShift_finsetSup {ι : Type*} (t : Finset ι) (g : ι → RepFuncAlgebra A) :
    repShift (t.sup g) = t.sup (fun i ↦ repShift (g i)) := by ext xs; simp

/-- Pointwise strong algebra structure on `RepFuncAlgebra A` induced by `SA : StrongAlgebra A`. -/
def StrongAlgebra.repFuncStrongAlgebra (SA : StrongAlgebra A) :
    StrongAlgebra (RepFuncAlgebra A) where
  imp f g xs := SA.imp (f xs) (g xs)
  isImplication := isImplication_iff_eq_top_of_le_and_trans.mpr
    ⟨fun _ _ hfg ↦ funext fun xs ↦ SA.imp_eq_top_of_le (hfg xs),
      fun f g h xs ↦ SA.imp_trans (f xs) (g xs) (h xs)⟩
/-- Definitional equality for `Order.StrongAlgebra.repFuncStrongAlgebra`. -/
theorem StrongAlgebra.repFuncStrongAlgebra_def (SA : StrongAlgebra A) :
    SA.repFuncStrongAlgebra.imp = fun f g xs ↦ SA.imp (f xs) (g xs) := by rfl
/-- Pointwise evaluation of `SA.repFuncStrongAlgebra.imp`. -/
@[simp, grind =] theorem StrongAlgebra.repFuncStrongAlgebra_imp_apply (SA : StrongAlgebra A)
    (f g : RepFuncAlgebra A) (xs : ℕ → A) :
    SA.repFuncStrongAlgebra.imp f g xs = SA.imp (f xs) (g xs) := by rfl

/-- `Order.repLocaleEmbed` sends `⊤` to `⊤`. -/
@[simp, grind =] theorem repLocaleEmbed_top : repLocaleEmbed (⊤ : A) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_repLocaleEmbed_iff.mpr fun _ ↦ le_top
/-- `Order.repLocaleEmbed` sends `⊥` to `⊥`. -/
@[simp, grind =] theorem repLocaleEmbed_bot : repLocaleEmbed (⊥ : A) = ⊥ :=
  eq_bot_iff.mpr fun f hf ↦ by
    have hbot : f = ⊥ := le_bot_iff.mp fun xs ↦ by simpa using mem_repLocaleEmbed_iff.mp hf xs
    exact hbot ▸ (⊥ : RepLocale A).bot_mem
/-- `Order.repLocaleEmbed` preserves binary joins. -/
@[simp, grind =] theorem repLocaleEmbed_sup (a b : A) :
    repLocaleEmbed (a ⊔ b) = repLocaleEmbed a ⊔ repLocaleEmbed b := by
  refine le_antisymm (fun f hf ↦ ?_)
    (sup_le (repLocaleEmbed_le_iff.mpr le_sup_left) (repLocaleEmbed_le_iff.mpr le_sup_right))
  have hf' : f ≤ repConst a ⊔ repConst b := fun xs ↦ mem_repLocaleEmbed_iff.mp hf xs
  have hdecomp : f = (f ⊓ repConst a) ⊔ (f ⊓ repConst b) := by
    rw [← inf_sup_left, inf_eq_left.mpr hf']
  rw [hdecomp]
  exact (repLocaleEmbed a ⊔ repLocaleEmbed b).sup_mem
    ((le_sup_left : repLocaleEmbed a ≤ repLocaleEmbed a ⊔ repLocaleEmbed b)
      (mem_repLocaleEmbed_iff.mpr inf_le_right))
    ((le_sup_right : repLocaleEmbed b ≤ repLocaleEmbed a ⊔ repLocaleEmbed b)
      (mem_repLocaleEmbed_iff.mpr inf_le_right))

/-- Join-preserving shift-ideal operator
$\nabla I = \{f \in \mathcal{B} \mid \exists g \in I,\ f \le s(g)\}$ on `RepLocale A`. -/
def repNabla : RepLocale A →o RepLocale A where
  toFun I :=
    { carrier := {f : RepFuncAlgebra A | ∃ g ∈ I, f ≤ repShift g}
      lower' := fun _ _ hxy ⟨g, hgI, hyg⟩ ↦ ⟨g, hgI, hxy.trans hyg⟩
      nonempty' := ⟨⊥, ⊥, I.bot_mem, bot_le⟩
      directed' := fun f₁ ⟨g₁, hg₁, hf₁⟩ f₂ ⟨g₂, hg₂, hf₂⟩ ↦
        ⟨f₁ ⊔ f₂, ⟨g₁ ⊔ g₂, I.sup_mem hg₁ hg₂, fun xs ↦ sup_le_sup (hf₁ xs) (hf₂ xs)⟩,
          le_sup_left, le_sup_right⟩ }
  monotone' _ _ hIJ _ := fun ⟨g, hgI, hfg⟩ ↦ ⟨g, hIJ hgI, hfg⟩
/-- Definitional carrier characterization for `Order.repNabla`. -/
theorem repNabla_def (I : RepLocale A) :
    (repNabla I : Set (RepFuncAlgebra A)) =
      {f : RepFuncAlgebra A | ∃ g ∈ I, f ≤ repShift g} := by rfl
/-- Membership characterization for `Order.repNabla I`. -/
@[simp, grind =] theorem mem_repNabla_iff {I : RepLocale A} {f : RepFuncAlgebra A} :
    f ∈ repNabla I ↔ ∃ g ∈ I, f ≤ repShift g := by rfl
/-- `Order.repNabla` preserves arbitrary suprema `sSup` on `RepLocale A`. -/
theorem repNabla_sSup (S : Set (RepLocale A)) :
    repNabla (sSup S) = sSup (repNabla '' S) := by
  refine le_antisymm (fun f hf ↦ ?_) (sSup_le ?_)
  · obtain ⟨g, hgS, hfg⟩ := mem_repNabla_iff.mp hf
    obtain ⟨t, h, hth, hgt⟩ := Order.Ideal.mem_sSup_iff_exists_finset.mp hgS
    have hf_le : f ≤ t.sup (fun J ↦ repShift (h J)) :=
      (hfg.trans fun xs ↦ hgt (fun n ↦ xs (n + 1))).trans_eq (repShift_finsetSup t h)
    refine (sSup (repNabla '' S)).lower hf_le
      ((sSup (repNabla '' S)).finsetSup_mem_iff.mpr fun J hJt ↦ ?_)
    exact le_sSup (Set.mem_image_of_mem repNabla (hth J hJt).1)
      (mem_repNabla_iff.mpr ⟨h J, (hth J hJt).2, le_rfl⟩)
  · rintro _ ⟨I, hIS, rfl⟩; exact repNabla.monotone (le_sSup hIS)
/-- `Order.repNabla` preserves indexed suprema `iSup` on `RepLocale A`. -/
theorem repNabla_iSup {ι : Sort*} (K : ι → RepLocale A) :
    repNabla (⨆ i, K i) = ⨆ i, repNabla (K i) := by
  rw [iSup, repNabla_sSup, sSup_image, iSup_range]

/-- Right adjoint $\Delta : \mathrm{RepLocale}(A) \to \mathrm{RepLocale}(A)$ of `repNabla`, given
by $\Delta J = \bigsqcup \{I \mid \nabla I \le J\}$. -/
noncomputable def repDelta : RepLocale A →o RepLocale A where
  toFun J := sSup {I : RepLocale A | repNabla I ≤ J}
  monotone' _ _ h₁₂ := sSup_le_sSup fun _ hI ↦ hI.trans h₁₂
/-- Definitional equality for `Order.repDelta`. -/
theorem repDelta_def (J : RepLocale A) :
    repDelta J = sSup {I : RepLocale A | repNabla I ≤ J} := by rfl
/-- Galois connection $\nabla \dashv \Delta$ between `repNabla` and `repDelta`. -/
theorem galoisConnection_repNabla_repDelta :
    GaloisConnection (repNabla (A := A)) (repDelta (A := A)) := fun I J ↦
  ⟨fun h ↦ by rw [repDelta_def]; exact le_sSup h, fun h ↦ by
    rw [repDelta_def] at h
    refine ((repNabla.monotone h).trans_eq (repNabla_sSup _)).trans (sSup_le ?_)
    rintro _ ⟨K, hKJ, rfl⟩; exact hKJ⟩
/-- Adjunction equivalence `repNabla I ≤ J ↔ I ≤ repDelta J`. -/
@[simp, grind =] theorem repNabla_le_iff_le_repDelta {I J : RepLocale A} :
    repNabla I ≤ J ↔ I ≤ repDelta J := galoisConnection_repNabla_repDelta I J
/-- `Order.repDelta` preserves `⊤`. -/
@[simp, grind =] theorem repDelta_top : repDelta (⊤ : RepLocale A) = ⊤ :=
  galoisConnection_repNabla_repDelta.u_top
/-- `Order.repDelta` preserves binary meets. -/
@[simp, grind =] theorem repDelta_inf (I J : RepLocale A) :
    repDelta (I ⊓ J) = repDelta I ⊓ repDelta J := galoisConnection_repNabla_repDelta.u_inf

namespace StrongAlgebra

/-- Monotone operator
$F(I) = \{f \in \mathcal{B} \mid \exists g \in I,\ f \le (x_0 \to_{\mathcal{B}} s(g))\}$ on
`RepLocale A` attached to `SA : StrongAlgebra A`. -/
def repOpF (SA : StrongAlgebra A) : RepLocale A →o RepLocale A where
  toFun I :=
    { carrier := {f : RepFuncAlgebra A | ∃ g ∈ I, f ≤ fun xs ↦ SA.imp (xs 0) (repShift g xs)}
      lower' := fun _ _ hxy ⟨g, hgI, hyg⟩ ↦ ⟨g, hgI, hxy.trans hyg⟩
      nonempty' := ⟨⊥, ⊥, I.bot_mem, bot_le⟩
      directed' := fun f₁ ⟨g₁, hg₁, hf₁⟩ f₂ ⟨g₂, hg₂, hf₂⟩ ↦
        ⟨f₁ ⊔ f₂, ⟨g₁ ⊔ g₂, I.sup_mem hg₁ hg₂, fun xs ↦ sup_le
          ((hf₁ xs).trans (SA.monotone_right (xs 0) (le_sup_left : repShift g₁ xs ≤ _)))
          ((hf₂ xs).trans (SA.monotone_right (xs 0) (le_sup_right : repShift g₂ xs ≤ _)))⟩,
          le_sup_left, le_sup_right⟩ }
  monotone' _ _ hIJ _ := fun ⟨g, hgI, hfg⟩ ↦ ⟨g, hIJ hgI, hfg⟩
/-- Definitional carrier characterization for `Order.StrongAlgebra.repOpF`. -/
theorem repOpF_def (SA : StrongAlgebra A) (I : RepLocale A) :
    (SA.repOpF I : Set (RepFuncAlgebra A)) =
      {f : RepFuncAlgebra A | ∃ g ∈ I, f ≤ fun xs ↦ SA.imp (xs 0) (repShift g xs)} := by rfl
/-- Membership characterization for `SA.repOpF I`. -/
@[grind =] theorem mem_repOpF_iff {SA : StrongAlgebra A} {I : RepLocale A}
    {f : RepFuncAlgebra A} :
    f ∈ SA.repOpF I ↔ ∃ g ∈ I, f ≤ fun xs ↦ SA.imp (xs 0) (repShift g xs) := by rfl

private lemma mem_repOpF_repLocaleEmbed_iff {SA : StrongAlgebra A} {a : A}
    {f : RepFuncAlgebra A} :
    f ∈ SA.repOpF (repLocaleEmbed a) ↔ f ≤ fun xs ↦ SA.imp (xs 0) a := by
  rw [mem_repOpF_iff]
  refine ⟨fun ⟨g, hg, hfg⟩ xs ↦ (hfg xs).trans (SA.monotone_right (xs 0)
    (mem_repLocaleEmbed_iff.mp hg (fun n ↦ xs (n + 1)))),
    fun hf ↦ ⟨repConst a, mem_repLocaleEmbed_iff.mpr le_rfl, by simpa using hf⟩⟩

/-- Transferred strong algebra on the ideal locale `RepLocale A`, defined from the Heyting
implication by $I \to_{\mathcal{H}} J = \Delta(F(I) \Rightarrow F(J))$. -/
noncomputable def repLocaleStrongAlgebra (SA : StrongAlgebra A) :
    StrongAlgebra (RepLocale A) :=
  (StrongAlgebra.ofHeyting (RepLocale A)).transfer SA.repOpF repDelta repDelta_top repDelta_inf
/-- Definitional equality for `Order.StrongAlgebra.repLocaleStrongAlgebra`. -/
theorem repLocaleStrongAlgebra_def (SA : StrongAlgebra A) :
    SA.repLocaleStrongAlgebra =
      (StrongAlgebra.ofHeyting (RepLocale A)).transfer SA.repOpF repDelta
        repDelta_top repDelta_inf := by rfl
/-- Implication formula for `SA.repLocaleStrongAlgebra`. -/
@[simp, grind =] theorem repLocaleStrongAlgebra_imp (SA : StrongAlgebra A)
    (I J : RepLocale A) :
    SA.repLocaleStrongAlgebra.imp I J = repDelta (SA.repOpF I ⇨ SA.repOpF J) := by rfl
/-- Adjunction-style characterization of `SA.repLocaleStrongAlgebra.imp`. -/
theorem repNabla_inf_repOpF_le_iff (SA : StrongAlgebra A) (K I J : RepLocale A) :
    repNabla K ⊓ SA.repOpF I ≤ SA.repOpF J ↔ K ≤ SA.repLocaleStrongAlgebra.imp I J := by
  rw [repLocaleStrongAlgebra_imp, ← repNabla_le_iff_le_repDelta, le_himp_iff]

/-- `repLocaleEmbed` preserves the implication of `SA`:
$i(a \to_A b) = i(a) \to_{\mathcal{H}} i(b)$. -/
theorem repLocaleEmbed_imp (SA : StrongAlgebra A) (a b : A) :
    repLocaleEmbed (SA.imp a b) =
      SA.repLocaleStrongAlgebra.imp (repLocaleEmbed a) (repLocaleEmbed b) := by
  have hyoneda : ∀ I : RepLocale A, I ≤ repLocaleEmbed (SA.imp a b) ↔
      I ≤ SA.repLocaleStrongAlgebra.imp (repLocaleEmbed a) (repLocaleEmbed b) := fun I ↦ by
    rw [← SA.repNabla_inf_repOpF_le_iff]; refine ⟨fun hI f hf ↦ ?_, fun h f hfI ↦ ?_⟩
    · change f ∈ repNabla I ∧ f ∈ SA.repOpF (repLocaleEmbed a) at hf
      obtain ⟨g, hgI, hfg⟩ := mem_repNabla_iff.mp hf.1
      rw [mem_repOpF_repLocaleEmbed_iff] at hf ⊢; intro xs
      have hgab := mem_repLocaleEmbed_iff.mp (hI hgI) (fun n ↦ xs (n + 1))
      exact (le_inf (hf.2 xs) ((hfg xs).trans hgab)).trans (SA.imp_trans (xs 0) a b)
    · rw [mem_repLocaleEmbed_iff]; intro ys
      let h_func : RepFuncAlgebra A := repShift f ⊓ fun xs ↦ SA.imp (xs 0) a
      have hh_mem : h_func ∈ repNabla I ⊓ SA.repOpF (repLocaleEmbed a) :=
        ⟨mem_repNabla_iff.mpr ⟨f, hfI, inf_le_left⟩,
          mem_repOpF_repLocaleEmbed_iff.mpr inf_le_right⟩
      let xs : ℕ → A := fun | 0 => a | n + 1 => ys n
      simpa [h_func, xs] using mem_repOpF_repLocaleEmbed_iff.mp (h hh_mem) xs
  exact le_antisymm ((hyoneda _).mp le_rfl) ((hyoneda _).mpr le_rfl)

/-- Bundled strong algebra embedding
$i : (A, \to_A) \hookrightarrow (\mathcal{H}, \to_{\mathcal{H}})$ into `RepLocale A`. -/
noncomputable def repLocaleEmbedding (SA : StrongAlgebra A) :
    StrongAlgebraEmbedding SA SA.repLocaleStrongAlgebra :=
  { toFun := repLocaleEmbed, map_sup' := repLocaleEmbed_sup, map_inf' := repLocaleEmbed_inf,
    map_top' := repLocaleEmbed_top, map_bot' := repLocaleEmbed_bot,
    map_imp' := SA.repLocaleEmbed_imp, map_le_map_iff' := repLocaleEmbed_le_iff }
/-- Definitional equality for the underlying map of `Order.StrongAlgebra.repLocaleEmbedding`. -/
theorem coe_repLocaleEmbedding (SA : StrongAlgebra A) :
    ⇑SA.repLocaleEmbedding = repLocaleEmbed := by rfl
/-- Evaluation of `SA.repLocaleEmbedding` on `a : A`. -/
@[simp, grind =] theorem repLocaleEmbedding_apply (SA : StrongAlgebra A) (a : A) :
    SA.repLocaleEmbedding a = repLocaleEmbed a := by rfl

/-- If `SA` is open, then the locale strong algebra `SA.repLocaleStrongAlgebra` is open. -/
theorem isOpen_repLocaleStrongAlgebra_of_isOpen {SA : StrongAlgebra A} (hSA : SA.IsOpen) :
    SA.repLocaleStrongAlgebra.IsOpen := by
  rw [SA.repLocaleStrongAlgebra.isOpen_iff_le_imp_inf]; intro I J
  rw [← SA.repNabla_inf_repOpF_le_iff]; intro f hf
  change f ∈ repNabla I ∧ f ∈ SA.repOpF J at hf
  obtain ⟨g, hgI, hfg⟩ := mem_repNabla_iff.mp hf.1
  obtain ⟨h, hhJ, hfh⟩ := mem_repOpF_iff.mp hf.2
  refine mem_repOpF_iff.mpr
    ⟨g ⊓ h, ⟨I.lower inf_le_left hgI, J.lower inf_le_right hhJ⟩, fun xs ↦ ?_⟩
  have hgh := (SA.isOpen_iff_le_imp_inf.mp hSA) (repShift g xs) (repShift h xs)
  exact (le_inf (hfh xs) ((hfg xs).trans hgh)).trans
    (SA.imp_trans (xs 0) (repShift h xs) (repShift (g ⊓ h) xs))
/-- `SA.repLocaleStrongAlgebra` is open if and only if `SA` is open. -/
@[simp, grind =] theorem isOpen_repLocaleStrongAlgebra_iff (SA : StrongAlgebra A) :
    SA.repLocaleStrongAlgebra.IsOpen ↔ SA.IsOpen :=
  ⟨SA.repLocaleEmbedding.isOpen_of_isOpen, SA.isOpen_repLocaleStrongAlgebra_of_isOpen⟩

/-- Locale representation theorem: every strong algebra `SA` over a bounded distributive lattice
`A` embeds into a strong algebra `SH` over a locale `H` in the same universe with a
join-preserving operator `nabla` and monotone `F` satisfying
`nabla x ⊓ F y ≤ F z ↔ x ≤ SH.imp y z`, preserving openness when `SA` is open. -/
theorem exists_locale_representation (SA : StrongAlgebra A) :
    ∃ (H : Type u) (_ : _root_.Order.Frame H) (SH : StrongAlgebra H)
      (_ : StrongAlgebraEmbedding SA SH) (nabla : H →o H) (F : H →o H),
      (∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) ∧
      (∀ x y z : H, nabla x ⊓ F y ≤ F z ↔ x ≤ SH.imp y z) ∧ (SA.IsOpen → SH.IsOpen) :=
  ⟨RepLocale A, inferInstance, SA.repLocaleStrongAlgebra, SA.repLocaleEmbedding, repNabla,
    SA.repOpF, repNabla_sSup, SA.repNabla_inf_repOpF_le_iff,
    SA.isOpen_repLocaleStrongAlgebra_of_isOpen⟩

/-- Every strong algebra `SA` embeds into a strong algebra over a locale `H` constructed from the
Heyting implication `(StrongAlgebra.ofHeyting H)` via `StrongAlgebra.transfer` along a monotone
map `f : H →o H` and a finite-meet-preserving monotone map `g : H →o H`. -/
theorem exists_locale_heyting_transfer_embedding (SA : StrongAlgebra A) :
    ∃ (H : Type u) (_ : _root_.Order.Frame H) (f : H →o H) (g : H →o H)
      (hg_top : g ⊤ = ⊤) (hg_inf : ∀ x y : H, g (x ⊓ y) = g x ⊓ g y)
      (_ : StrongAlgebraEmbedding SA ((StrongAlgebra.ofHeyting H).transfer f g hg_top hg_inf)),
      SA.IsOpen → ((StrongAlgebra.ofHeyting H).transfer f g hg_top hg_inf).IsOpen :=
  ⟨RepLocale A, inferInstance, SA.repOpF, repDelta, repDelta_top, repDelta_inf,
    SA.repLocaleEmbedding, SA.isOpen_repLocaleStrongAlgebra_of_isOpen⟩
end StrongAlgebra
end RepFuncLattice

/-! ### Kripke–Neighbourhood Spaces over Compact Priestley Spaces -/

/-- A *Kripke–neighbourhood space* (KN-space) over a compact Priestley space `X` is a `KNFrame X`
whose algebra of admissible subsets is `{U : Set X | IsClopen U}`. -/
structure KNSpace (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] extends KNFrame X where
  /-- Admissible subsets of a KN-space are precisely the clopen subsets of `X`. -/
  admSets_eq : admSets = {U : Set X | IsClopen U}

namespace KNSpace
section Basic
variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]

/-- Construct a `KNSpace X` directly from the four clopen compatibility conditions on a compact
Priestley space `X`. -/
def mkOfClopen (rel : SetRel X X) (nbhd : X → Set (KNUpset X {U : Set X | IsClopen U}))
    (rel_of_le_left : ∀ {x y z : X}, x ≤ y → (y, z) ∈ rel → (x, z) ∈ rel)
    (nbhd_mono : ∀ {x : X} {U V : KNUpset X {U : Set X | IsClopen U}},
      U ≤ V → U ∈ nbhd x → V ∈ nbhd x)
    (isClopen_diamond : ∀ {U : Set X}, IsClopen U → IsClopen (diamondRel rel U))
    (isClopen_nbhdOf : ∀ U : KNUpset X {U : Set X | IsClopen U},
      IsClopen {x : X | U ∈ nbhd x}) : KNSpace X :=
  { rel := rel, admSets := {U : Set X | IsClopen U}, nbhd := nbhd,
    rel_of_le_left := rel_of_le_left, nbhd_mono := nbhd_mono, univ_mem := isClopen_univ,
    union_mem := fun hU hV ↦ hU.union hV, compl_mem := fun hU ↦ hU.compl,
    diamond_mem := isClopen_diamond, nbhdOf_mem := isClopen_nbhdOf, admSets_eq := rfl }
/-- Accessibility relation of `KNSpace.mkOfClopen`. -/
@[simp, grind =] theorem mkOfClopen_rel (rel : SetRel X X)
    (nbhd : X → Set (KNUpset X {U : Set X | IsClopen U})) (hrel) (hmono) (hdiam) (hnbhd) :
    (mkOfClopen rel nbhd hrel hmono hdiam hnbhd).rel = rel := by rfl
/-- Admissible set family of `KNSpace.mkOfClopen`. -/
@[simp, grind =] theorem mkOfClopen_admSets (rel : SetRel X X)
    (nbhd : X → Set (KNUpset X {U : Set X | IsClopen U})) (hrel) (hmono) (hdiam) (hnbhd) :
    (mkOfClopen rel nbhd hrel hmono hdiam hnbhd).admSets = {U : Set X | IsClopen U} := by rfl
/-- A subset of `X` is admissible in a KN-space `KX` iff it is clopen. -/
@[simp, grind =] theorem mem_admSets_iff {KX : KNSpace X} {U : Set X} :
    U ∈ KX.admSets ↔ IsClopen U := by rw [KX.admSets_eq]; rfl

/-- Type of admissible (clopen) upsets of a KN-space `KX`. -/
abbrev Upset (KX : KNSpace X) : Type _ := KX.toKNFrame.Upset
/-- Every upset `U : KX.Upset` of a KN-space is clopen in `X`. -/
theorem isClopen_upset (KX : KNSpace X) (U : KX.Upset) : IsClopen (U : Set X) :=
  KX.mem_admSets_iff.mp U.mem_admSets

/-- Canonical order isomorphism between `KX.Upset` and `ClopenUpperSet X`. -/
def upsetEquivClopenUpperSet (KX : KNSpace X) : KX.Upset ≃o ClopenUpperSet X where
  toFun U := ClopenUpperSet.ofIsClopen (U : Set X) (KX.isClopen_upset U) U.isUpperSet
  invFun V := ⟨(V : Set X), V.upper, KX.mem_admSets_iff.mpr V.isClopen⟩
  left_inv _ := KNUpset.ext fun _ ↦ Iff.rfl
  right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl
/-- Underlying set of `KX.upsetEquivClopenUpperSet U`. -/
@[simp, grind =] theorem coe_upsetEquivClopenUpperSet (KX : KNSpace X) (U : KX.Upset) :
    (KX.upsetEquivClopenUpperSet U : Set X) = (U : Set X) := by rfl
/-- Underlying set of `KX.upsetEquivClopenUpperSet.symm V`. -/
@[simp, grind =] theorem coe_upsetEquivClopenUpperSet_symm (KX : KNSpace X)
    (V : ClopenUpperSet X) : (KX.upsetEquivClopenUpperSet.symm V : Set X) = (V : Set X) := by rfl
/-- Pointwise membership in `KX.upsetEquivClopenUpperSet.symm V`. -/
@[simp, grind =] theorem mem_upsetEquivClopenUpperSet_symm_iff (KX : KNSpace X)
    {V : ClopenUpperSet X} {x : X} : x ∈ KX.upsetEquivClopenUpperSet.symm V ↔ x ∈ V := by rfl

/-- The strong algebra $\mathfrak{A}(\mathcal{X})$ associated to a KN-space `KX`. -/
def strongAlgebra (KX : KNSpace X) : StrongAlgebra KX.Upset := KX.toKNFrame.strongAlgebra
/-- Definitional equality for `Order.KNSpace.strongAlgebra`. -/
theorem strongAlgebra_def (KX : KNSpace X) :
    KX.strongAlgebra = KX.toKNFrame.strongAlgebra := by rfl
/-- Pointwise membership formula for `KX.strongAlgebra.imp U V`. -/
@[simp, grind =] theorem mem_strongAlgebra_imp_iff {KX : KNSpace X} {U V : KX.Upset} {x : X} :
    x ∈ KX.strongAlgebra.imp U V ↔
      ∀ y : X, (x, y) ∈ KX.rel → U ∈ KX.nbhd y → V ∈ KX.nbhd y := by rfl

/-- Openness of a KN-space `KX`, inherited from its underlying `KNFrame`. -/
def IsOpen (KX : KNSpace X) : Prop := KX.toKNFrame.IsOpen
/-- Definitional equality for `Order.KNSpace.IsOpen`. -/
theorem isOpen_def (KX : KNSpace X) : KX.IsOpen = KX.toKNFrame.IsOpen := by rfl
/-- `KX.toKNFrame` is open iff `KX` is open. -/
@[simp, grind =] theorem isOpen_toKNFrame_iff (KX : KNSpace X) :
    KX.toKNFrame.IsOpen ↔ KX.IsOpen := by rfl
/-- Closedness of a KN-space `KX`, inherited from its underlying `KNFrame`. -/
def IsClosed (KX : KNSpace X) : Prop := KX.toKNFrame.IsClosed
/-- Definitional equality for `Order.KNSpace.IsClosed`. -/
theorem isClosed_def (KX : KNSpace X) : KX.IsClosed = KX.toKNFrame.IsClosed := by rfl
/-- `KX.toKNFrame` is closed iff `KX` is closed. -/
@[simp, grind =] theorem isClosed_toKNFrame_iff (KX : KNSpace X) :
    KX.toKNFrame.IsClosed ↔ KX.IsClosed := by rfl
/-- If a KN-space `KX` is open, then `KX.strongAlgebra` is open. -/
theorem isOpen_strongAlgebra_of_isOpen {KX : KNSpace X} (hKX : KX.IsOpen) :
    KX.strongAlgebra.IsOpen := by
  rw [strongAlgebra_def]
  exact KX.toKNFrame.isOpen_strongAlgebra_of_isOpen (KX.isOpen_toKNFrame_iff.mpr hKX)
/-- If a KN-space `KX` is closed, then `KX.strongAlgebra` is closed. -/
theorem isClosed_strongAlgebra_of_isClosed {KX : KNSpace X} (hKX : KX.IsClosed) :
    KX.strongAlgebra.IsClosed := by
  rw [strongAlgebra_def]
  exact KX.toKNFrame.isClosed_strongAlgebra_of_isClosed (KX.isClosed_toKNFrame_iff.mpr hKX)
end Basic
end KNSpace

/-! ### Priestley-Spectrum KN-Space Attached to a Locale Representation Tuple -/

section LocaleToKNSpace
variable {H : Type u} [_root_.Order.Frame H]

/-- Accessibility relation $R = \{(P, Q) \in \mathcal{F}_p(H)^2 \mid \nabla[P] \subseteq Q\}$ on
`PrimeFilterSpectrum H` induced by `nabla : H →o H`. -/
def localeRepRel (nabla : H →o H) :
    SetRel (PrimeFilterSpectrum H) (PrimeFilterSpectrum H) := {p | ∀ x ∈ p.1, nabla x ∈ p.2}
/-- Definitional equality for `Order.localeRepRel`. -/
theorem localeRepRel_def (nabla : H →o H) :
    localeRepRel nabla = {p | ∀ x ∈ p.1, nabla x ∈ p.2} := by rfl
/-- Membership characterization for `Order.localeRepRel nabla`. -/
@[simp, grind =] theorem mem_localeRepRel_iff {nabla : H →o H} {P Q : PrimeFilterSpectrum H} :
    (P, Q) ∈ localeRepRel nabla ↔ ∀ x ∈ P, nabla x ∈ Q := by rfl

/-- Neighbourhood assignment
$N(P) = \{U \in \mathrm{CU}(\mathcal{F}_p(H)) \mid \exists a \in H,\ i(a) \subseteq U \land
F(a) \in P\}$ on `PrimeFilterSpectrum H` induced by `F : H →o H`. -/
def localeRepNbhd (F : H →o H) (P : PrimeFilterSpectrum H) :
    Set (KNUpset (PrimeFilterSpectrum H) {U : Set (PrimeFilterSpectrum H) | IsClopen U}) :=
  {U | ∃ a : H, PrimeFilterSpectrum.basicOpen a ⊆ (U : Set (PrimeFilterSpectrum H)) ∧ F a ∈ P}
/-- Definitional equality for `Order.localeRepNbhd`. -/
theorem localeRepNbhd_def (F : H →o H) (P : PrimeFilterSpectrum H) :
    localeRepNbhd F P =
      {U : KNUpset (PrimeFilterSpectrum H) {U : Set (PrimeFilterSpectrum H) | IsClopen U} |
        ∃ a : H, PrimeFilterSpectrum.basicOpen a ⊆ (U : Set (PrimeFilterSpectrum H)) ∧
          F a ∈ P} := by rfl
/-- Membership characterization for `Order.localeRepNbhd F P`. -/
@[grind =] theorem mem_localeRepNbhd_iff {F : H →o H} {P : PrimeFilterSpectrum H}
    {U : KNUpset (PrimeFilterSpectrum H) {U : Set (PrimeFilterSpectrum H) | IsClopen U}} :
    U ∈ localeRepNbhd F P ↔
      ∃ a : H, PrimeFilterSpectrum.basicOpen a ⊆ (U : Set (PrimeFilterSpectrum H)) ∧
        F a ∈ P := by rfl

private lemma isClopen_setOf_mem_localeRepNbhd (F : H →o H)
    (U : KNUpset (PrimeFilterSpectrum H) {U : Set (PrimeFilterSpectrum H) | IsClopen U}) :
    IsClopen {P : PrimeFilterSpectrum H | U ∈ localeRepNbhd F P} := by
  let Ucl := ClopenUpperSet.ofIsClopen (U : Set (PrimeFilterSpectrum H)) U.mem_admSets U.isUpperSet
  obtain ⟨a, ha⟩ := PrimeFilterSpectrum.toClopenUpperSet_surjective Ucl
  have hUeq : (U : Set (PrimeFilterSpectrum H)) = PrimeFilterSpectrum.basicOpen a := by
    simpa [Ucl] using
      congrArg (SetLike.coe : ClopenUpperSet (PrimeFilterSpectrum H) → Set _) ha.symm
  have heq : {P : PrimeFilterSpectrum H | U ∈ localeRepNbhd F P} =
      PrimeFilterSpectrum.basicOpen (F a) := Set.ext fun P ↦ by
    rw [Set.mem_ofPred_eq, mem_localeRepNbhd_iff, hUeq, PrimeFilterSpectrum.mem_basicOpen_iff]
    exact ⟨fun ⟨b, hb, hFb⟩ ↦
        P.mem_of_le (F.monotone (PrimeFilterSpectrum.toClopenUpperSet_le_iff.mp hb)) hFb,
      fun hFa ↦ ⟨a, Set.Subset.rfl, hFa⟩⟩
  exact heq ▸ PrimeFilterSpectrum.isClopen_basicOpen (F a)

private def nablaSupFilter (nabla : H →o H) (P : PrimeFilterSpectrum H) (u : H) :
    _root_.Order.PFilter H :=
  _root_.Order.IsPFilter.toPFilter <|
    _root_.Order.IsPFilter.of_def (F := {z : H | ∃ p ∈ P, nabla p ⊓ u ≤ z})
      ⟨⊤, ⊤, P.top_mem, le_top⟩
      (fun x ⟨p₁, hp₁, hx⟩ y ⟨p₂, hp₂, hy⟩ ↦
        ⟨x ⊓ y, ⟨p₁ ⊓ p₂, P.inf_mem_iff.mpr ⟨hp₁, hp₂⟩,
          le_inf ((inf_le_inf_right u (nabla.monotone inf_le_left)).trans hx)
            ((inf_le_inf_right u (nabla.monotone inf_le_right)).trans hy)⟩,
          inf_le_left, inf_le_right⟩)
      (fun {_ _} hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩)

private lemma exists_rel_mem_notMem_of_forall_not_le (nabla : H →o H)
    (P : PrimeFilterSpectrum H) {u v : H} (h : ∀ p ∈ P, ¬ nabla p ⊓ u ≤ v) :
    ∃ Q : PrimeFilterSpectrum H, (P, Q) ∈ localeRepRel nabla ∧ u ∈ Q ∧ v ∉ Q := by
  have hdisj : Disjoint (nablaSupFilter nabla P u : Set H)
      (_root_.Order.Ideal.principal v : Set H) := Set.disjoint_left.mpr fun _ ⟨p, hpP, hpuz⟩ hzv ↦
    h p hpP (hpuz.trans (_root_.Order.Ideal.mem_principal.mp hzv))
  obtain ⟨Q₀, hQ₀, hGQ₀, hQ₀v⟩ := Order.PFilter.exists_isPrime_disjoint_ideal hdisj
  exact ⟨⟨Q₀, hQ₀⟩,
    mem_localeRepRel_iff.mpr fun x hxP ↦ hGQ₀ ⟨x, hxP, inf_le_left⟩,
    hGQ₀ ⟨⊤, P.top_mem, inf_le_right⟩,
    Set.disjoint_right.mp hQ₀v _root_.Order.Ideal.mem_principal_self⟩

private noncomputable def localeRepRightAdjoint (nabla : H →o H) : H →o H where
  toFun y := sSup {x : H | nabla x ≤ y}
  monotone' _ _ h₁₂ := sSup_le_sSup fun _ hx ↦ hx.trans h₁₂

private lemma galoisConnection_localeRepRightAdjoint {nabla : H →o H}
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) :
    GaloisConnection nabla (localeRepRightAdjoint nabla) := fun _ _ ↦
  ⟨fun h ↦ le_sSup h, fun h ↦
    ((nabla.monotone h).trans_eq (hnabla _)).trans (sSup_le fun _ ⟨_, hzy, hEq⟩ ↦ hEq ▸ hzy)⟩

/-- Auxiliary implication $a \to_{\nabla} b = \Delta(a \Rightarrow b)$ on `H` associated to a
join-preserving operator `nabla : H →o H`, where $\Delta$ is the right adjoint of $\nabla$. -/
noncomputable def localeRepImpNabla (nabla : H →o H) (a b : H) : H :=
  localeRepRightAdjoint nabla (a ⇨ b)
/-- Definitional formula for `Order.localeRepImpNabla`. -/
theorem localeRepImpNabla_def (nabla : H →o H) (a b : H) :
    localeRepImpNabla nabla a b = sSup {c : H | nabla c ≤ a ⇨ b} := by rfl
/-- Adjunction law for `localeRepImpNabla`: `c ≤ localeRepImpNabla nabla a b ↔ nabla c ⊓ a ≤ b`. -/
theorem le_localeRepImpNabla_iff {nabla : H →o H}
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) {a b c : H} :
    c ≤ localeRepImpNabla nabla a b ↔ nabla c ⊓ a ≤ b := by
  change c ≤ localeRepRightAdjoint nabla (a ⇨ b) ↔ nabla c ⊓ a ≤ b
  rw [← (galoisConnection_localeRepRightAdjoint hnabla).le_iff_le, le_himp_iff]
/-- `localeRepImpNabla nabla` satisfies `IsImplication` whenever `nabla` preserves `sSup`. -/
theorem isImplication_localeRepImpNabla {nabla : H →o H}
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) :
    IsImplication (localeRepImpNabla nabla) := by
  have hgc := galoisConnection_localeRepRightAdjoint hnabla
  exact isImplication_transferImplication (isImplication_himp H) monotone_id
    hgc.u_top (fun _ _ ↦ hgc.u_inf)

/-- Relational diamond identity
$\lozenge_R(i(a) \cap i(b)^{\mathrm{c}}) = i(a \to_{\nabla} b)^{\mathrm{c}}$ on
`PrimeFilterSpectrum H`. -/
theorem diamondRel_localeRepRel_basicOpen_inter_compl {nabla : H →o H}
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (a b : H) :
    diamondRel (localeRepRel nabla)
      (PrimeFilterSpectrum.basicOpen a ∩ (PrimeFilterSpectrum.basicOpen b)ᶜ) =
      (PrimeFilterSpectrum.basicOpen (localeRepImpNabla nabla a b))ᶜ := by
  ext P; simp only [mem_diamondRel_iff, Set.mem_inter_iff, Set.mem_compl_iff,
    PrimeFilterSpectrum.mem_basicOpen_iff, mem_localeRepRel_iff]
  refine ⟨fun ⟨Q, ⟨haQ, hbQ⟩, hPQ⟩ hImp ↦ hbQ (Q.mem_of_le
      ((le_localeRepImpNabla_iff hnabla).mp le_rfl) (Q.inf_mem_iff.mpr ⟨hPQ _ hImp, haQ⟩)),
    fun hnotMem ↦ ?_⟩
  obtain ⟨Q, hPQ, haQ, hbQ⟩ := exists_rel_mem_notMem_of_forall_not_le nabla P
    (u := a) (v := b) fun p hpP hle ↦
      hnotMem (P.mem_of_le ((le_localeRepImpNabla_iff hnabla).mpr hle) hpP)
  exact ⟨Q, ⟨haQ, hbQ⟩, mem_localeRepRel_iff.mp hPQ⟩

private lemma isClopen_diamondRel_localeRepRel {nabla : H →o H}
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S))
    {U : Set (PrimeFilterSpectrum H)} (hU : IsClopen U) :
    IsClopen (diamondRel (localeRepRel nabla) U) := by
  obtain ⟨n, a, b, rfl⟩ :=
    PrimeFilterSpectrum.exists_finset_eq_biUnion_basicOpen_inter_compl_of_isClopen hU
  rw [diamondRel_iUnion]; refine isClopen_iUnion_of_finite fun r ↦ ?_
  rw [diamondRel_localeRepRel_basicOpen_inter_compl hnabla (a r) (b r)]
  exact (PrimeFilterSpectrum.isClopen_basicOpen _).compl

/-- The KN-space on `PrimeFilterSpectrum H` induced by a join-preserving operator `nabla : H →o H`
and a monotone operator `F : H →o H`. -/
noncomputable def localeRepKNSpace (nabla : H →o H)
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (F : H →o H) :
    KNSpace (PrimeFilterSpectrum H) :=
  KNSpace.mkOfClopen (localeRepRel nabla) (localeRepNbhd F)
    (fun hP₁₂ hP₂Q ↦
      mem_localeRepRel_iff.mpr fun y hy ↦ (mem_localeRepRel_iff.mp hP₂Q) y (hP₁₂ hy))
    (fun hUV hU ↦ by
      obtain ⟨a, haU, hFa⟩ := mem_localeRepNbhd_iff.mp hU
      exact mem_localeRepNbhd_iff.mpr ⟨a, haU.trans hUV, hFa⟩)
    (isClopen_diamondRel_localeRepRel hnabla) (isClopen_setOf_mem_localeRepNbhd F)
/-- Accessibility relation of `localeRepKNSpace nabla hnabla F`. -/
@[simp, grind =] theorem localeRepKNSpace_rel (nabla : H →o H)
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (F : H →o H) :
    (localeRepKNSpace nabla hnabla F).rel = localeRepRel nabla := by rfl
/-- Neighbourhood membership characterization for `localeRepKNSpace nabla hnabla F`. -/
@[grind =] theorem mem_localeRepKNSpace_nbhd_iff {nabla : H →o H}
    {hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)} {F : H →o H}
    {P : PrimeFilterSpectrum H} {U : (localeRepKNSpace nabla hnabla F).Upset} :
    U ∈ (localeRepKNSpace nabla hnabla F).nbhd P ↔
      ∃ a : H, PrimeFilterSpectrum.basicOpen a ⊆ (U : Set (PrimeFilterSpectrum H)) ∧
        F a ∈ P := by rfl

/-- Spectral clopen upset $i(a)$ inside `(localeRepKNSpace nabla hnabla F).Upset`. -/
noncomputable def localeRepUpset (nabla : H →o H)
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (F : H →o H) (a : H) :
    (localeRepKNSpace nabla hnabla F).Upset :=
  (localeRepKNSpace nabla hnabla F).upsetEquivClopenUpperSet.symm
    (PrimeFilterSpectrum.toClopenUpperSet a)
/-- Definitional equality for `Order.localeRepUpset`. -/
theorem localeRepUpset_def (nabla : H →o H)
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (F : H →o H) (a : H) :
    localeRepUpset nabla hnabla F a =
      (localeRepKNSpace nabla hnabla F).upsetEquivClopenUpperSet.symm
        (PrimeFilterSpectrum.toClopenUpperSet a) := by rfl
/-- Underlying set of `localeRepUpset nabla hnabla F a` is `PrimeFilterSpectrum.basicOpen a`. -/
@[simp, grind =] theorem coe_localeRepUpset (nabla : H →o H)
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (F : H →o H) (a : H) :
    (localeRepUpset nabla hnabla F a : Set (PrimeFilterSpectrum H)) =
      PrimeFilterSpectrum.basicOpen a := by
  rw [localeRepUpset_def, KNSpace.coe_upsetEquivClopenUpperSet_symm,
    PrimeFilterSpectrum.coe_toClopenUpperSet]
/-- Pointwise membership in `localeRepUpset nabla hnabla F a`. -/
@[simp, grind =] theorem mem_localeRepUpset_iff {nabla : H →o H}
    {hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)} {F : H →o H}
    {a : H} {P : PrimeFilterSpectrum H} :
    P ∈ localeRepUpset nabla hnabla F a ↔ a ∈ P := by
  rw [localeRepUpset_def, KNSpace.mem_upsetEquivClopenUpperSet_symm_iff,
    PrimeFilterSpectrum.mem_toClopenUpperSet_iff]
/-- `localeRepUpset nabla hnabla F a` is a neighbourhood of `P` iff `F a ∈ P`. -/
@[simp, grind =] theorem localeRepUpset_mem_nbhd_iff (nabla : H →o H)
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (F : H →o H) (a : H)
    (P : PrimeFilterSpectrum H) :
    localeRepUpset nabla hnabla F a ∈ (localeRepKNSpace nabla hnabla F).nbhd P ↔ F a ∈ P := by
  rw [mem_localeRepKNSpace_nbhd_iff, coe_localeRepUpset]
  exact ⟨fun ⟨b, hb, hFb⟩ ↦
      P.mem_of_le (F.monotone (PrimeFilterSpectrum.toClopenUpperSet_le_iff.mp hb)) hFb,
    fun hFa ↦ ⟨a, Set.Subset.rfl, hFa⟩⟩

/-- Strong algebra embedding $i : (H, \to_H) \hookrightarrow \mathfrak{A}(\mathcal{X})$ of a locale
strong algebra `SH` with adjunction-like pair `(nabla, F)` into
`localeRepKNSpace nabla hnabla F`. -/
noncomputable def localeRepKNSpaceEmbedding (SH : StrongAlgebra H) (nabla : H →o H)
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (F : H →o H)
    (hadj : ∀ x y z : H, nabla x ⊓ F y ≤ F z ↔ x ≤ SH.imp y z) :
    StrongAlgebraEmbedding SH (localeRepKNSpace nabla hnabla F).strongAlgebra where
  toFun := localeRepUpset nabla hnabla F
  map_sup' a b := by simp [localeRepUpset_def]
  map_inf' a b := by simp [localeRepUpset_def]
  map_top' := by simp [localeRepUpset_def]
  map_bot' := by simp [localeRepUpset_def]
  map_imp' a b := KNUpset.ext fun P ↦ by
    rw [mem_localeRepUpset_iff, KNSpace.mem_strongAlgebra_imp_iff]
    simp only [localeRepKNSpace_rel, mem_localeRepRel_iff, localeRepUpset_mem_nbhd_iff]
    refine ⟨fun habP Q hPQ hFaQ ↦ Q.mem_of_le ((hadj (SH.imp a b) a b).mpr le_rfl)
        (Q.inf_mem_iff.mpr ⟨hPQ _ habP, hFaQ⟩), fun hall ↦ ?_⟩
    by_contra habP
    obtain ⟨Q, hPQ, hFaQ, hFbQ⟩ := exists_rel_mem_notMem_of_forall_not_le nabla P
      (u := F a) (v := F b) fun p hpP hle ↦ habP (P.mem_of_le ((hadj p a b).mp hle) hpP)
    exact hFbQ (hall Q (mem_localeRepRel_iff.mp hPQ) hFaQ)
  map_le_map_iff' := by simp [localeRepUpset_def]
/-- Evaluation of `localeRepKNSpaceEmbedding` on `a : H`. -/
@[simp, grind =] theorem localeRepKNSpaceEmbedding_apply (SH : StrongAlgebra H) (nabla : H →o H)
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (F : H →o H)
    (hadj : ∀ x y z : H, nabla x ⊓ F y ≤ F z ↔ x ≤ SH.imp y z) (a : H) :
    localeRepKNSpaceEmbedding SH nabla hnabla F hadj a = localeRepUpset nabla hnabla F a := by rfl

/-- If the locale strong algebra `SH` is open, then `localeRepKNSpace nabla hnabla F` is open. -/
theorem isOpen_localeRepKNSpace_of_isOpen {SH : StrongAlgebra H} {nabla : H →o H}
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) {F : H →o H}
    (hadj : ∀ x y z : H, nabla x ⊓ F y ≤ F z ↔ x ≤ SH.imp y z) (hSH : SH.IsOpen) :
    (localeRepKNSpace nabla hnabla F).IsOpen := by
  let KX := localeRepKNSpace nabla hnabla F
  let emb := localeRepKNSpaceEmbedding SH nabla hnabla F hadj
  rw [KNSpace.isOpen_def, KNFrame.isOpen_iff]; intro P Q U V hPU hPQ hVQ
  obtain ⟨a, ha⟩ := PrimeFilterSpectrum.toClopenUpperSet_surjective (KX.upsetEquivClopenUpperSet U)
  obtain ⟨b, hb⟩ := PrimeFilterSpectrum.toClopenUpperSet_surjective (KX.upsetEquivClopenUpperSet V)
  have hUa : U = emb a := by
    change U = KX.upsetEquivClopenUpperSet.symm (PrimeFilterSpectrum.toClopenUpperSet a)
    rw [ha, OrderIso.symm_apply_apply]
  have hVb : V = emb b := by
    change V = KX.upsetEquivClopenUpperSet.symm (PrimeFilterSpectrum.toClopenUpperSet b)
    rw [hb, OrderIso.symm_apply_apply]
  subst hUa hVb
  have hle : emb a ≤ KX.strongAlgebra.imp (emb b) (emb a ⊓ emb b) := by
    rw [← map_inf, ← emb.map_imp, emb.map_le_map_iff]; exact (SH.isOpen_iff_le_imp_inf.mp hSH) a b
  exact KNSpace.mem_strongAlgebra_imp_iff.mp (hle hPU) Q hPQ hVQ
/-- Openness of `localeRepKNSpace nabla hnabla F` is equivalent to openness of `SH`. -/
theorem isOpen_localeRepKNSpace_iff (SH : StrongAlgebra H) (nabla : H →o H)
    (hnabla : ∀ S : Set H, nabla (sSup S) = sSup (nabla '' S)) (F : H →o H)
    (hadj : ∀ x y z : H, nabla x ⊓ F y ≤ F z ↔ x ≤ SH.imp y z) :
    (localeRepKNSpace nabla hnabla F).IsOpen ↔ SH.IsOpen :=
  ⟨fun hKX ↦ (localeRepKNSpaceEmbedding SH nabla hnabla F hadj).isOpen_of_isOpen
      (KNSpace.isOpen_strongAlgebra_of_isOpen hKX),
    isOpen_localeRepKNSpace_of_isOpen hnabla hadj⟩
end LocaleToKNSpace

/-! ### General KN-Space and Full KN-Frame Representation Theorems -/

/-- Underlying compact Priestley carrier space
$\mathcal{F}_p(\mathrm{Ideal}(A^{\mathbb{N}} \to A))$ for the KN-space representation of strong
algebras over `A`. -/
abbrev RepSpectrum (A : Type u) [DistribLattice A] [BoundedOrder A] : Type u :=
  PrimeFilterSpectrum (RepLocale A)

namespace StrongAlgebra
section Representation
variable {A : Type u} [DistribLattice A] [BoundedOrder A]

/-- Canonical KN-space on `RepSpectrum A` representing `SA : StrongAlgebra A`. -/
noncomputable def repKNSpace (SA : StrongAlgebra A) : KNSpace (RepSpectrum A) :=
  localeRepKNSpace repNabla repNabla_sSup SA.repOpF
/-- Definitional equality for `Order.StrongAlgebra.repKNSpace`. -/
theorem repKNSpace_def (SA : StrongAlgebra A) :
    SA.repKNSpace = localeRepKNSpace repNabla repNabla_sSup SA.repOpF := by rfl

/-- Canonical strong algebra embedding $i : (A, \to_A) \hookrightarrow \mathfrak{A}(\mathcal{X})$
of `SA` into the strong algebra of `SA.repKNSpace`. -/
noncomputable def repKNSpaceEmbedding (SA : StrongAlgebra A) :
    StrongAlgebraEmbedding SA SA.repKNSpace.strongAlgebra :=
  (localeRepKNSpaceEmbedding SA.repLocaleStrongAlgebra repNabla repNabla_sSup SA.repOpF
    SA.repNabla_inf_repOpF_le_iff).comp SA.repLocaleEmbedding
/-- Underlying subset of `SA.repKNSpaceEmbedding a` in `RepSpectrum A`. -/
@[simp, grind =] theorem coe_repKNSpaceEmbedding_apply (SA : StrongAlgebra A) (a : A) :
    (SA.repKNSpaceEmbedding a : Set (RepSpectrum A)) =
      PrimeFilterSpectrum.basicOpen (repLocaleEmbed a) := by
  change (localeRepUpset repNabla repNabla_sSup SA.repOpF (repLocaleEmbed a) :
    Set (RepSpectrum A)) = _
  exact coe_localeRepUpset repNabla repNabla_sSup SA.repOpF (repLocaleEmbed a)

/-- If `SA` is an open strong algebra, then its representing KN-space `SA.repKNSpace` is open. -/
theorem isOpen_repKNSpace_of_isOpen {SA : StrongAlgebra A} (hSA : SA.IsOpen) :
    SA.repKNSpace.IsOpen :=
  isOpen_localeRepKNSpace_of_isOpen repNabla_sSup SA.repNabla_inf_repOpF_le_iff
    (SA.isOpen_repLocaleStrongAlgebra_of_isOpen hSA)
/-- `SA.repKNSpace` is open if and only if `SA` is open. -/
@[simp, grind =] theorem isOpen_repKNSpace_iff (SA : StrongAlgebra A) :
    SA.repKNSpace.IsOpen ↔ SA.IsOpen := by
  rw [repKNSpace_def, isOpen_localeRepKNSpace_iff _ _ _ _ SA.repNabla_inf_repOpF_le_iff,
    SA.isOpen_repLocaleStrongAlgebra_iff]

/-- KN-space representation theorem: for every strong algebra `SA` over a bounded distributive
lattice `A`, there exist a compact Priestley space `X` in the same universe, a KN-space `KX` on
`X`, and a strong algebra embedding of `SA` into `KX.strongAlgebra` such that `KX` is open
whenever `SA` is open. -/
theorem exists_knSpace_representation (SA : StrongAlgebra A) :
    ∃ (X : Type u) (_ : PartialOrder X) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : PriestleySpace X) (KX : KNSpace X)
      (_ : StrongAlgebraEmbedding SA KX.strongAlgebra), SA.IsOpen → KX.IsOpen :=
  ⟨RepSpectrum A, inferInstance, inferInstance, inferInstance, inferInstance, SA.repKNSpace,
    SA.repKNSpaceEmbedding, SA.isOpen_repKNSpace_of_isOpen⟩

/-- Canonical full KN-frame on `RepSpectrum A` representing `SA : StrongAlgebra A`, obtained by
applying `KNFrame.toFull` to `SA.repKNSpace`. -/
noncomputable def repFullKNFrame (SA : StrongAlgebra A) : KNFrame (RepSpectrum A) :=
  SA.repKNSpace.toKNFrame.toFull
/-- Definitional equality for `Order.StrongAlgebra.repFullKNFrame`. -/
theorem repFullKNFrame_def (SA : StrongAlgebra A) :
    SA.repFullKNFrame = SA.repKNSpace.toKNFrame.toFull := by rfl
/-- `SA.repFullKNFrame` is a full KN-frame (`admSets = Set.univ`). -/
theorem isFull_repFullKNFrame (SA : StrongAlgebra A) : SA.repFullKNFrame.IsFull :=
  SA.repKNSpace.toKNFrame.isFull_toFull
/-- Canonical strong algebra embedding of `SA` into the strong algebra of `SA.repFullKNFrame`. -/
noncomputable def repFullKNFrameEmbedding (SA : StrongAlgebra A) :
    StrongAlgebraEmbedding SA SA.repFullKNFrame.strongAlgebra :=
  SA.repKNSpace.toKNFrame.toFullEmbedding.comp SA.repKNSpaceEmbedding
/-- Underlying subset of `SA.repFullKNFrameEmbedding a` in `RepSpectrum A`. -/
@[simp, grind =] theorem coe_repFullKNFrameEmbedding_apply (SA : StrongAlgebra A) (a : A) :
    (SA.repFullKNFrameEmbedding a : Set (RepSpectrum A)) =
      PrimeFilterSpectrum.basicOpen (repLocaleEmbed a) := by
  change (SA.repKNSpace.toKNFrame.toFullUpset (SA.repKNSpaceEmbedding a) : Set (RepSpectrum A)) = _
  rw [KNFrame.coe_toFullUpset, SA.coe_repKNSpaceEmbedding_apply]

/-- Full KN-frame representation corollary: every strong algebra `SA` over a bounded distributive
lattice `A` admits a strong algebra embedding into the strong algebra of a full KN-frame in the
same universe. -/
theorem exists_full_knFrame_representation (SA : StrongAlgebra A) :
    ∃ (K : Type u) (_ : PartialOrder K) (FK : KNFrame K)
      (_ : StrongAlgebraEmbedding SA FK.strongAlgebra), FK.IsFull :=
  ⟨RepSpectrum A, inferInstance, SA.repFullKNFrame, SA.repFullKNFrameEmbedding,
    SA.isFull_repFullKNFrame⟩
end Representation
end StrongAlgebra

/-! ### Concrete Instantiations on `TopologicalSpace.Opens ℝ` -/

section OpensRealExamples

/-- KN-space embedding of the non-open, non-closed unit-shift strong algebra
`Order.realShiftStrongAlgebra` on the infinite locale `TopologicalSpace.Opens ℝ`. -/
noncomputable def realShiftRepKNSpaceEmbedding :
    StrongAlgebraEmbedding realShiftStrongAlgebra
      realShiftStrongAlgebra.repKNSpace.strongAlgebra :=
  realShiftStrongAlgebra.repKNSpaceEmbedding
/-- The KN-space representing `Order.realShiftStrongAlgebra` is not open. -/
theorem not_isOpen_realShiftRepKNSpace : ¬ realShiftStrongAlgebra.repKNSpace.IsOpen := by
  rw [realShiftStrongAlgebra.isOpen_repKNSpace_iff]; exact not_isOpen_realShiftStrongAlgebra
/-- The strong algebra of the KN-space representing `Order.realShiftStrongAlgebra` is not
closed. -/
theorem not_isClosed_realShiftRepKNSpace_strongAlgebra :
    ¬ realShiftStrongAlgebra.repKNSpace.strongAlgebra.IsClosed :=
  fun h ↦ not_isClosed_realShiftStrongAlgebra
    (realShiftStrongAlgebra.repKNSpaceEmbedding.isClosed_of_isClosed h)
/-- Full KN-frame embedding of `Order.realShiftStrongAlgebra` on `TopologicalSpace.Opens ℝ`. -/
noncomputable def realShiftRepFullKNFrameEmbedding :
    StrongAlgebraEmbedding realShiftStrongAlgebra
      realShiftStrongAlgebra.repFullKNFrame.strongAlgebra :=
  realShiftStrongAlgebra.repFullKNFrameEmbedding
/-- KN-space embedding of the Heyting strong algebra on `TopologicalSpace.Opens ℝ`. -/
noncomputable def opensRealHeytingRepKNSpaceEmbedding :
    StrongAlgebraEmbedding (StrongAlgebra.ofHeyting (TopologicalSpace.Opens ℝ))
      (StrongAlgebra.ofHeyting (TopologicalSpace.Opens ℝ)).repKNSpace.strongAlgebra :=
  (StrongAlgebra.ofHeyting (TopologicalSpace.Opens ℝ)).repKNSpaceEmbedding
/-- The KN-space representing `StrongAlgebra.ofHeyting (TopologicalSpace.Opens ℝ)` is open. -/
theorem isOpen_opensRealHeytingRepKNSpace :
    (StrongAlgebra.ofHeyting (TopologicalSpace.Opens ℝ)).repKNSpace.IsOpen :=
  (StrongAlgebra.ofHeyting (TopologicalSpace.Opens ℝ)).isOpen_repKNSpace_of_isOpen
    (StrongAlgebra.isOpen_ofHeyting _)

end OpensRealExamples

end Order
end Papers.arxiv_2405_04625
