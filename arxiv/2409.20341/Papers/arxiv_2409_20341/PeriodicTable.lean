module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.Atoms

/-!
# Conway's Periodic Table of 94 Elements (`E`)

Formalizes the complete periodic table of 94 audioactive elements from the Appendix of
`arXiv:2409.20341` (`main.tex:1120–1222`): 92 common elements (`H` through `U`) and 2 transuranic
elements (`Np`, `Pu`), together with their exact audioactive derivations.

## Main definitions

- `Element`: enumeration of the 94 elements (`H .. U`, `Np`, `Pu`).
- `Element.word`, `Element.derivation`: the atom word and Appendix derivation of each element.
- `periodicElements`: the 94-element `Finset (List Sym)` denoted `E` in Section 3.3.
- `commonElements`, `transuranicElements`: the 92 common and 2 transuranic subsets of `E`.

## Main results

- `periodicElements_card`, `commonElements_card`, `transuranicElements_card`: exact cardinalities
  `94`, `92`, and `2`.
- `element_word_isAtom`: every element is an atom in `DayOne`.
- `element_derivation_splits`: every element's audioactive derivation splits into its Appendix
  factors.
- `periodicElements_closed_atomicFactor`: `E` is closed under taking atomic factors of
  `audioactive`.
- `periodicElements_surjective_atomicFactor`: every element of `E` appears as an atomic factor of
  `audioactive e'` for some `e' ∈ E`.
- `periodicElements_subset_outputLang`: `E ⊆ E_n` for every `n : ℕ`.
-/

namespace Papers.arxiv_2409_20341

public section

/-- Convert a list of digits (`1`, `2`, `3`, `4` for `1, 2, 3, d`) to a word over `Sym`. -/
@[expose] def wordOfDigits : List Nat → List Sym
  | [] => []
  | 1 :: rest => .one :: wordOfDigits rest
  | 2 :: rest => .two :: wordOfDigits rest
  | 3 :: rest => .three :: wordOfDigits rest
  | _ :: rest => .d :: wordOfDigits rest

/-- The 94 elements of Conway's audioactive periodic table (Appendix of `arXiv:2409.20341`):
92 common elements (`H`–`U`) and 2 transuranic elements (`Np`, `Pu`). -/
inductive Element : Type
  | H | He | Li | Be | B | C | N | O
  | F | Ne | Na | Mg | Al | Si | P | S
  | Cl | Ar | K | Ca | Sc | Ti | V | Cr
  | Mn | Fe | Co | Ni | Cu | Zn | Ga | Ge
  | As | Se | Br | Kr | Rb | Sr | Y | Zr
  | Nb | Mo | Tc | Ru | Rh | Pd | Ag | Cd
  | In | Sn | Sb | Te | I | Xe | Cs | Ba
  | La | Ce | Pr | Nd | Pm | Sm | Eu | Gd
  | Tb | Dy | Ho | Er | Tm | Yb | Lu | Hf
  | Ta | W | Re | Os | Ir | Pt | Au | Hg
  | Tl | Pb | Bi | Po | At | Rn | Fr | Ra
  | Ac | Th | Pa | U | Np | Pu
  deriving DecidableEq, Repr

/-- Complete list of all 94 elements in Appendix order. -/
@[expose] def Element.all : List Element := [
  .H, .He, .Li, .Be, .B, .C, .N, .O, .F, .Ne,
  .Na, .Mg, .Al, .Si, .P, .S, .Cl, .Ar, .K, .Ca,
  .Sc, .Ti, .V, .Cr, .Mn, .Fe, .Co, .Ni, .Cu, .Zn,
  .Ga, .Ge, .As, .Se, .Br, .Kr, .Rb, .Sr, .Y, .Zr,
  .Nb, .Mo, .Tc, .Ru, .Rh, .Pd, .Ag, .Cd, .In, .Sn,
  .Sb, .Te, .I, .Xe, .Cs, .Ba, .La, .Ce, .Pr, .Nd,
  .Pm, .Sm, .Eu, .Gd, .Tb, .Dy, .Ho, .Er, .Tm, .Yb,
  .Lu, .Hf, .Ta, .W, .Re, .Os, .Ir, .Pt, .Au, .Hg,
  .Tl, .Pb, .Bi, .Po, .At, .Rn, .Fr, .Ra, .Ac, .Th,
  .Pa, .U, .Np, .Pu
]

/-- Whether an element is one of the 92 common elements (`H`–`U`). -/
@[expose] def Element.isCommon : Element → Bool
  | .Np | .Pu => false
  | _ => true

/-- Whether an element is one of the 2 transuranic elements (`Np`, `Pu`). -/
@[expose] def Element.isTransuranic : Element → Bool
  | .Np | .Pu => true
  | _ => false

/-- The explicit atom word over `A = {1, 2, 3, d}` of each element (Appendix table). -/
@[expose] def Element.word : Element → List Sym
  | .H => wordOfDigits [2, 2]
  | .He => wordOfDigits [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2,
      2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | .Li => wordOfDigits [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2,
      2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | .Be => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3,
      2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | .B => wordOfDigits [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2,
      1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | .C => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1,
      1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | .N => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | .O => wordOfDigits [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | .F => wordOfDigits [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | .Ne => wordOfDigits [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | .Na => wordOfDigits [1, 2, 3, 2, 2, 2, 1, 1, 2]
  | .Mg => wordOfDigits [3, 1, 1, 3, 3, 2, 2, 1, 1, 2]
  | .Al => wordOfDigits [1, 1, 1, 3, 2, 2, 2, 1, 1, 2]
  | .Si => wordOfDigits [1, 3, 2, 2, 1, 1, 2]
  | .P => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2]
  | .S => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 2]
  | .Cl => wordOfDigits [1, 3, 2, 1, 1, 2]
  | .Ar => wordOfDigits [3, 1, 1, 2]
  | .K => wordOfDigits [1, 1, 1, 2]
  | .Ca => wordOfDigits [1, 2]
  | .Sc => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2]
  | .Ti => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 1, 1, 2]
  | .V => wordOfDigits [1, 3, 2, 1, 1, 3, 1, 2]
  | .Cr => wordOfDigits [3, 1, 1, 3, 2]
  | .Mn => wordOfDigits [1, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2]
  | .Fe => wordOfDigits [1, 3, 1, 2, 2, 1, 1, 2]
  | .Co => wordOfDigits [3, 2, 1, 1, 2]
  | .Ni => wordOfDigits [1, 1, 1, 3, 3, 1, 1, 2]
  | .Cu => wordOfDigits [1, 3, 1, 1, 1, 2]
  | .Zn => wordOfDigits [3, 1, 2]
  | .Ga => wordOfDigits [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 3, 2]
  | .Ge => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 2, 2, 2]
  | .As => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1,
      1, 3, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 2]
  | .Se => wordOfDigits [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2]
  | .Br => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2]
  | .Kr => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2]
  | .Rb => wordOfDigits [1, 3, 2, 1, 1, 2, 2, 1, 1, 2]
  | .Sr => wordOfDigits [3, 1, 1, 2, 1, 1, 2]
  | .Y => wordOfDigits [1, 1, 1, 2, 1, 3, 3]
  | .Zr => wordOfDigits [1, 2, 3, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1]
  | .Nb => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 2, 2, 1,
      1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1]
  | .Mo => wordOfDigits [1, 3, 2, 1, 1, 3, 2, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1]
  | .Tc => wordOfDigits [3, 1, 1, 3, 2, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1]
  | .Ru => wordOfDigits [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1]
  | .Rh => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1]
  | .Pd => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1]
  | .Ag => wordOfDigits [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1]
  | .Cd => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 1, 1]
  | .In => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1]
  | .Sn => wordOfDigits [1, 3, 2, 1, 1]
  | .Sb => wordOfDigits [3, 1, 1, 2, 2, 2, 1]
  | .Te => wordOfDigits [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 1, 1]
  | .I => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1]
  | .Xe => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1]
  | .Cs => wordOfDigits [1, 3, 2, 1, 1, 3, 2, 1]
  | .Ba => wordOfDigits [3, 1, 1, 3, 1, 1]
  | .La => wordOfDigits [1, 1, 1, 3, 1]
  | .Ce => wordOfDigits [1, 3, 2, 1, 1, 3, 3, 1, 1, 2]
  | .Pr => wordOfDigits [3, 1, 1, 3, 1, 1, 1, 2]
  | .Nd => wordOfDigits [1, 1, 1, 3, 1, 2]
  | .Pm => wordOfDigits [1, 3, 2]
  | .Sm => wordOfDigits [3, 1, 1, 3, 3, 2]
  | .Eu => wordOfDigits [1, 1, 1, 3, 2, 2, 2]
  | .Gd => wordOfDigits [1, 3, 2, 2, 1, 1, 3, 3, 1, 1, 2]
  | .Tb => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2]
  | .Dy => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2]
  | .Ho => wordOfDigits [1, 3, 2, 1, 1, 3, 2]
  | .Er => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 2]
  | .Tm => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 1, 1, 2]
  | .Yb => wordOfDigits [1, 3, 2, 1, 1, 3, 1, 1, 1, 2]
  | .Lu => wordOfDigits [3, 1, 1, 3, 1, 2]
  | .Hf => wordOfDigits [1, 1, 1, 3, 2]
  | .Ta => wordOfDigits [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2,
      2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | .W => wordOfDigits [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2,
      2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | .Re => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3,
      2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | .Os => wordOfDigits [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2,
      1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | .Ir => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1,
      1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | .Pt => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | .Au => wordOfDigits [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | .Hg => wordOfDigits [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | .Tl => wordOfDigits [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | .Pb => wordOfDigits [1, 2, 3, 2, 2, 2, 1, 1, 3]
  | .Bi => wordOfDigits [3, 1, 1, 3, 3, 2, 2, 1, 1, 3]
  | .Po => wordOfDigits [1, 1, 1, 3, 2, 2, 2, 1, 1, 3]
  | .At => wordOfDigits [1, 3, 2, 2, 1, 1, 3]
  | .Rn => wordOfDigits [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3]
  | .Fr => wordOfDigits [1, 1, 1, 3, 1, 2, 2, 1, 1, 3]
  | .Ra => wordOfDigits [1, 3, 2, 1, 1, 3]
  | .Ac => wordOfDigits [3, 1, 1, 3]
  | .Th => wordOfDigits [1, 1, 1, 3]
  | .Pa => wordOfDigits [1, 3]
  | .U => wordOfDigits [3]
  | .Np => wordOfDigits [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2,
      2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 4]
  | .Pu => wordOfDigits [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2,
      2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 4]

/-- The explicit Appendix audioactive derivation of each element. -/
@[expose] def Element.derivation : Element → List Element
  | .H => [.H]
  | .He => [.Hf, .Pa, .H, .Ca, .Li]
  | .Li => [.He]
  | .Be => [.Ge, .Ca, .Li]
  | .B => [.Be]
  | .C => [.B]
  | .N => [.C]
  | .O => [.N]
  | .F => [.O]
  | .Ne => [.F]
  | .Na => [.Ne]
  | .Mg => [.Pm, .Na]
  | .Al => [.Mg]
  | .Si => [.Al]
  | .P => [.Ho, .Si]
  | .S => [.P]
  | .Cl => [.S]
  | .Ar => [.Cl]
  | .K => [.Ar]
  | .Ca => [.K]
  | .Sc => [.Ho, .Pa, .H, .Ca, .Co]
  | .Ti => [.Sc]
  | .V => [.Ti]
  | .Cr => [.V]
  | .Mn => [.Cr, .Si]
  | .Fe => [.Mn]
  | .Co => [.Fe]
  | .Ni => [.Zn, .Co]
  | .Cu => [.Ni]
  | .Zn => [.Cu]
  | .Ga => [.Eu, .Ca, .Ac, .H, .Ca, .Zn]
  | .Ge => [.Ho, .Ga]
  | .As => [.Ge, .Na]
  | .Se => [.As]
  | .Br => [.Se]
  | .Kr => [.Br]
  | .Rb => [.Kr]
  | .Sr => [.Rb]
  | .Y => [.Sr, .U]
  | .Zr => [.Y, .H, .Ca, .Tc]
  | .Nb => [.Er, .Zr]
  | .Mo => [.Nb]
  | .Tc => [.Mo]
  | .Ru => [.Eu, .Ca, .Tc]
  | .Rh => [.Ho, .Ru]
  | .Pd => [.Rh]
  | .Ag => [.Pd]
  | .Cd => [.Ag]
  | .In => [.Cd]
  | .Sn => [.In]
  | .Sb => [.Pm, .Sn]
  | .Te => [.Eu, .Ca, .Sb]
  | .I => [.Ho, .Te]
  | .Xe => [.I]
  | .Cs => [.Xe]
  | .Ba => [.Cs]
  | .La => [.Ba]
  | .Ce => [.La, .H, .Ca, .Co]
  | .Pr => [.Ce]
  | .Nd => [.Pr]
  | .Pm => [.Nd]
  | .Sm => [.Pm, .Ca, .Zn]
  | .Eu => [.Sm]
  | .Gd => [.Eu, .Ca, .Co]
  | .Tb => [.Ho, .Gd]
  | .Dy => [.Tb]
  | .Ho => [.Dy]
  | .Er => [.Ho, .Pm]
  | .Tm => [.Er, .Ca, .Co]
  | .Yb => [.Tm]
  | .Lu => [.Yb]
  | .Hf => [.Lu]
  | .Ta => [.Hf, .Pa, .H, .Ca, .W]
  | .W => [.Ta]
  | .Re => [.Ge, .Ca, .W]
  | .Os => [.Re]
  | .Ir => [.Os]
  | .Pt => [.Ir]
  | .Au => [.Pt]
  | .Hg => [.Au]
  | .Tl => [.Hg]
  | .Pb => [.Tl]
  | .Bi => [.Pm, .Pb]
  | .Po => [.Bi]
  | .At => [.Po]
  | .Rn => [.Ho, .At]
  | .Fr => [.Rn]
  | .Ra => [.Fr]
  | .Ac => [.Ra]
  | .Th => [.Ac]
  | .Pa => [.Th]
  | .U => [.Pa]
  | .Np => [.Hf, .Pa, .H, .Ca, .Pu]
  | .Pu => [.Np]

/-- Witnessing parent element whose Appendix derivation contains `e` (surjectivity on `E`). -/
private def Element.parent : Element → Element
  | .H => .H
  | .He => .Li
  | .Li => .He
  | .Be => .B
  | .B => .C
  | .C => .N
  | .N => .O
  | .O => .F
  | .F => .Ne
  | .Ne => .Na
  | .Na => .Mg
  | .Mg => .Al
  | .Al => .Si
  | .Si => .P
  | .P => .S
  | .S => .Cl
  | .Cl => .Ar
  | .Ar => .K
  | .K => .Ca
  | .Ca => .He
  | .Sc => .Ti
  | .Ti => .V
  | .V => .Cr
  | .Cr => .Mn
  | .Mn => .Fe
  | .Fe => .Co
  | .Co => .Sc
  | .Ni => .Cu
  | .Cu => .Zn
  | .Zn => .Ni
  | .Ga => .Ge
  | .Ge => .Be
  | .As => .Se
  | .Se => .Br
  | .Br => .Kr
  | .Kr => .Rb
  | .Rb => .Sr
  | .Sr => .Y
  | .Y => .Zr
  | .Zr => .Nb
  | .Nb => .Mo
  | .Mo => .Tc
  | .Tc => .Zr
  | .Ru => .Rh
  | .Rh => .Pd
  | .Pd => .Ag
  | .Ag => .Cd
  | .Cd => .In
  | .In => .Sn
  | .Sn => .Sb
  | .Sb => .Te
  | .Te => .I
  | .I => .Xe
  | .Xe => .Cs
  | .Cs => .Ba
  | .Ba => .La
  | .La => .Ce
  | .Ce => .Pr
  | .Pr => .Nd
  | .Nd => .Pm
  | .Pm => .Mg
  | .Sm => .Eu
  | .Eu => .Ga
  | .Gd => .Tb
  | .Tb => .Dy
  | .Dy => .Ho
  | .Ho => .P
  | .Er => .Nb
  | .Tm => .Yb
  | .Yb => .Lu
  | .Lu => .Hf
  | .Hf => .He
  | .Ta => .W
  | .W => .Ta
  | .Re => .Os
  | .Os => .Ir
  | .Ir => .Pt
  | .Pt => .Au
  | .Au => .Hg
  | .Hg => .Tl
  | .Tl => .Pb
  | .Pb => .Bi
  | .Bi => .Po
  | .Po => .At
  | .At => .Rn
  | .Rn => .Fr
  | .Fr => .Ra
  | .Ra => .Ac
  | .Ac => .Ga
  | .Th => .Pa
  | .Pa => .He
  | .U => .Y
  | .Np => .Pu
  | .Pu => .Np

/-- The set `E` of all 94 common and transuranic elements (Section 3.3, Appendix). -/
def periodicElements : Finset (List Sym) :=
  (Element.all.map Element.word).toFinset

/-- The set of 92 common elements (`H`–`U`). -/
def commonElements : Finset (List Sym) :=
  ((Element.all.filter Element.isCommon).map Element.word).toFinset

/-- The set of 2 transuranic elements (`Np`, `Pu`). -/
def transuranicElements : Finset (List Sym) :=
  ((Element.all.filter Element.isTransuranic).map Element.word).toFinset

theorem Element.mem_all (e : Element) : e ∈ Element.all := by
  cases e <;> decide

theorem Element.all_nodup : Element.all.Nodup := by decide

theorem Element.all_length : Element.all.length = 94 := rfl

private theorem element_words_nodup : (Element.all.map Element.word).Nodup := by decide

theorem Element.word_injective : Function.Injective Element.word := by
  intro e₁ e₂ h
  have hinj := (List.nodup_map_iff_inj_on Element.all_nodup).mp element_words_nodup
  exact hinj e₁ (Element.mem_all e₁) e₂ (Element.mem_all e₂) h

theorem periodicElements_card : periodicElements.card = 94 := by
  unfold periodicElements
  rw [List.toFinset_card_of_nodup element_words_nodup]
  rfl

theorem commonElements_card : commonElements.card = 92 := by
  unfold commonElements
  have hnd : ((Element.all.filter Element.isCommon).map Element.word).Nodup :=
    List.Nodup.map Element.word_injective (Element.all_nodup.filter _)
  rw [List.toFinset_card_of_nodup hnd]
  rfl

theorem transuranicElements_card : transuranicElements.card = 2 := by
  unfold transuranicElements
  have hnd : ((Element.all.filter Element.isTransuranic).map Element.word).Nodup :=
    List.Nodup.map Element.word_injective (Element.all_nodup.filter _)
  rw [List.toFinset_card_of_nodup hnd]
  rfl

theorem mem_periodicElements_iff {w : List Sym} :
    w ∈ periodicElements ↔ ∃ e : Element, e.word = w := by
  unfold periodicElements
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨e, _, he⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨e, Element.mem_all e, he⟩⟩

theorem periodicElements_eq_union :
    periodicElements = commonElements ∪ transuranicElements := by
  ext w
  simp only [Finset.mem_union, periodicElements, commonElements, transuranicElements,
    List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨e, he, rfl⟩
    cases h : e.isCommon
    · right; refine ⟨e, ⟨he, ?_⟩, rfl⟩
      cases e <;> simp_all [Element.isCommon, Element.isTransuranic]
    · left; exact ⟨e, ⟨he, h⟩, rfl⟩
  · rintro (⟨e, ⟨he, _⟩, rfl⟩ | ⟨e, ⟨he, _⟩, rfl⟩) <;> exact ⟨e, he, rfl⟩

theorem commonElements_disjoint_transuranic :
    Disjoint commonElements transuranicElements := by
  rw [Finset.disjoint_left]
  intro w hc ht
  simp only [commonElements, transuranicElements, List.mem_toFinset, List.mem_map,
    List.mem_filter] at hc ht
  obtain ⟨e₁, ⟨_, h1⟩, rfl⟩ := hc
  obtain ⟨e₂, ⟨_, h2⟩, heq⟩ := ht
  have := Element.word_injective heq
  subst this
  cases e₂ <;> simp [Element.isCommon, Element.isTransuranic] at h1 h2

/-- If `x` splits into atoms `us`, then every atomic factor `v` of `x` belongs to `us`. -/
theorem mem_of_isAtomicFactor_of_splitsInto {x v : List Sym} {us : List (List Sym)}
    (hsp : SplitsInto x us) (hat : ∀ u ∈ us, IsAtom u) (hv : IsAtomicFactor v x) :
    v ∈ us := by
  obtain ⟨hsf, hv_at⟩ := isAtomicFactor_iff.mp hv
  obtain ⟨p, s, hpvs⟩ := isSplittingFactor_iff.mp hsf
  have hpvs' := splitsInto_iff.mp hpvs
  have hps_at : ∃ ps : List (List Sym), SplitsInto p ps ∧ ∀ b ∈ ps, IsAtom b := by
    by_cases hp : p = []
    · subst hp
      exact ⟨[], splitsInto_iff.mpr ⟨rfl, fun n ↦ by simpa using audioactive_iterate_nil n⟩,
        fun _ h ↦ by cases h⟩
    · exact exists_atomic_splitting p hp
  have hss_at : ∃ ss : List (List Sym), SplitsInto s ss ∧ ∀ b ∈ ss, IsAtom b := by
    by_cases hs : s = []
    · subst hs
      exact ⟨[], splitsInto_iff.mpr ⟨rfl, fun n ↦ by simpa using audioactive_iterate_nil n⟩,
        fun _ h ↦ by cases h⟩
    · exact exists_atomic_splitting s hs
  obtain ⟨ps, hps_sp, hps_atoms⟩ := hps_at
  obtain ⟨ss, hss_sp, hss_atoms⟩ := hss_at
  have hps_sp' := splitsInto_iff.mp hps_sp
  have hss_sp' := splitsInto_iff.mp hss_sp
  have hR_sp : SplitsInto x (ps ++ [v] ++ ss) := by
    refine splitsInto_iff.mpr ⟨?_, fun n ↦ ?_⟩
    · rw [hpvs'.1]
      simp [hps_sp'.1, hss_sp'.1, List.append_assoc]
    · rw [hpvs'.2 n]
      simp [hps_sp'.2 n, hss_sp'.2 n, List.append_assoc]
  have hR_at : ∀ b ∈ ps ++ [v] ++ ss, IsAtom b := by
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (hb | rfl) | hb
    · exact hps_atoms b hb
    · exact hv_at
    · exact hss_atoms b hb
  have heq := atomic_splitting_unique hR_sp hR_at hsp hat
  rw [← heq]
  simp

private def checkElementRow (e : Element) : Bool :=
  let w := e.word
  let ds := e.derivation.map Element.word
  let ym := joinBlocks ds
  atomCompactDFA.acceptsNat (w.map fun a ↦ a.toFin.val) &&
  (e.derivation != []) &&
  (audioactive w == ds.flatten) &&
  splittingCompactDFA.acceptsNat (ym.map fun c ↦ c.toFin.val) &&
  e.parent.derivation.contains e

private theorem all_elements_ok : Element.all.all checkElementRow = true := rfl

private theorem checkElementRow_eq_true (e : Element) : checkElementRow e = true :=
  List.all_eq_true.mp all_elements_ok e (Element.mem_all e)

/-- Every element in Conway's periodic table is an atom in `W_day-one`. -/
theorem element_word_isAtom (e : Element) : e.word ∈ DayOne ∧ IsAtom e.word := by
  have h := checkElementRow_eq_true e
  unfold checkElementRow at h
  simp only [Bool.and_eq_true] at h
  exact (atomCompactDFA_acceptsNat_iff e.word).mp h.1.1.1.1

/-- Every element's audioactive derivation splits into the factors listed in the Appendix table. -/
theorem element_derivation_splits (e : Element) :
    SplitsInto (audioactive e.word) (e.derivation.map Element.word) := by
  have h := checkElementRow_eq_true e
  unfold checkElementRow at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  have hne : e.derivation.map Element.word ≠ [] := by
    simp [h.1.1.1.2]
  have hspl := (isSplitting_iff_splittingCompactDFA _).mpr h.1.2
  have hsp := (isSplitting_iff.mp hspl).2
  rw [strip_joinBlocks, splitBlocks_joinBlocks hne] at hsp
  rwa [h.1.1.2]

/-- Exact characterization of the atomic factors of `audioactive e.word`. -/
theorem element_atomicFactor_iff (e : Element) (v : List Sym) :
    IsAtomicFactor v (audioactive e.word) ↔ ∃ e' ∈ e.derivation, v = e'.word := by
  have hsp := element_derivation_splits e
  have hat : ∀ u ∈ e.derivation.map Element.word, IsAtom u := by
    intro u hu
    obtain ⟨e', _, rfl⟩ := List.mem_map.mp hu
    exact (element_word_isAtom e').2
  constructor
  · intro hv
    have hmem := mem_of_isAtomicFactor_of_splitsInto hsp hat hv
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmem
    exact ⟨e', he', rfl⟩
  · rintro ⟨e', he', rfl⟩
    exact isAtomicFactor_iff.mpr
      ⟨splitsInto_mem_isSplittingFactor hsp (List.mem_map_of_mem he'), (element_word_isAtom e').2⟩

/-- `E` is closed under taking atomic factors of audioactive derivations. -/
theorem periodicElements_closed_atomicFactor {u v : List Sym}
    (hu : u ∈ periodicElements) (hv : IsAtomicFactor v (audioactive u)) :
    v ∈ periodicElements := by
  obtain ⟨e, rfl⟩ := mem_periodicElements_iff.mp hu
  obtain ⟨e', _, rfl⟩ := (element_atomicFactor_iff e v).mp hv
  exact mem_periodicElements_iff.mpr ⟨e', rfl⟩

/-- Every element of `E` occurs as an atomic factor of `audioactive u` for some `u ∈ E`. -/
theorem periodicElements_surjective_atomicFactor {v : List Sym} (hv : v ∈ periodicElements) :
    ∃ u ∈ periodicElements, u ∈ DayOne ∧ IsAtomicFactor v (audioactive u) := by
  obtain ⟨e, rfl⟩ := mem_periodicElements_iff.mp hv
  have h := checkElementRow_eq_true e
  unfold checkElementRow at h
  simp only [Bool.and_eq_true] at h
  have hmem : e ∈ e.parent.derivation := by simpa using h.2
  refine ⟨e.parent.word, mem_periodicElements_iff.mpr ⟨e.parent, rfl⟩,
    (element_word_isAtom e.parent).1, ?_⟩
  exact (element_atomicFactor_iff e.parent e.word).mpr ⟨e, hmem, rfl⟩

/-- Every element of `E` lies in `E_n = L_out(AtomicF ∘ Audio^n ∘ Src)` for every `n : ℕ`. -/
theorem periodicElements_subset_outputLang (n : ℕ) {v : List Sym} (hv : v ∈ periodicElements) :
    v ∈ ((atomicFactorTransducer.comp (audioTransducer.pow n)).comp
        (FST.srcTransducer.{0, 0, 0} Sym)).outputLang := by
  induction n generalizing v with
  | zero =>
    obtain ⟨e, rfl⟩ := mem_periodicElements_iff.mp hv
    obtain ⟨hday, hat⟩ := element_word_isAtom e
    rw [FST.outputLang_comp_src, FST.mem_outputLang_iff]
    refine ⟨e.word, ?_⟩
    rw [FST.translates_comp_iff]
    refine ⟨e.word, (translates_audio_pow_iff 0 e.word e.word).mpr ⟨Or.inl rfl, rfl⟩, ?_⟩
    rw [translates_atomicFactor_iff]
    refine ⟨hday, isAtomicFactor_iff.mpr ⟨isSplittingFactor_iff.mpr ⟨[], [], ?_⟩, hat⟩⟩
    exact splitsInto_iff.mpr ⟨by simp, fun k ↦ by simp [audioactive_iterate_nil]⟩
  | succ n ih =>
    obtain ⟨u, hu_mem, hu_day, hv_u⟩ := periodicElements_surjective_atomicFactor hv
    exact (mem_outputLang_atomicFactor_pow_succ_iff n v).mpr ⟨u, ih hu_mem, hu_day, hv_u⟩

end

end Papers.arxiv_2409_20341
