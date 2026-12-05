module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.CertYZPart26

/-!
# Auxiliary Certificate Subtrees (Part 27) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1368 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1369 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-7), 1, 1⟩), (2, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1370 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1371 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨0, 5, (-3)⟩), (5, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1372 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 11, (-5)⟩), (5, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩),
    (6, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1373 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨1, 5, (-3)⟩),
    (2, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1374 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨2, (-1), 0⟩),
    (1, .pos ⟨(-2), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1375 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨2, (-1), 0⟩),
    (1, .pos ⟨3, 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1376 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1377 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩),
    (1, .pos ⟨0, 2, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1378 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, 5, (-3)⟩),
    (2, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1379 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 11, (-5)⟩), (5, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩),
    (6, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1380 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, 5, (-3)⟩), (3, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1381 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 8, (-4)⟩),
    (4, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1382 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨3, 5, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1383 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨13, 0, (-3)⟩), (3, .nonneg ⟨(-3), (-1), 1⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1384 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-3)⟩), (3, .nonneg ⟨(-2), 1, 0⟩), (3, .nonneg ⟨(-3), (-1), 1⟩),
    (5, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1385 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩),
    (1, .nonneg ⟨0, 2, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1386 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .nonneg ⟨2, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1387 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨3, 5, (-3)⟩),
    (3, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1388 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 6, (-1)⟩), (3, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1389 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 3, (-1)⟩), (2, .nonneg ⟨0, (-3), 1⟩), (1, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨0, 2, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1390 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 5, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1391 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨2, 4, (-2)⟩), (2, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1392 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (6, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨5, 3, (-3)⟩),
    (3, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1393 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 2, (-1)⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1394 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-5), 5, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨2, (-1), 0⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1395 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨0, (-3), 1⟩),
    (1, .nonneg ⟨(-4), 4, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1396 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 3, (-1)⟩), (2, .nonneg ⟨0, (-3), 1⟩), (1, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨0, 2, (-1)⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n106_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1368, yz_fk40, yz_fk49, yz_fk1333
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1368, yz_fk40, yz_fk49, yz_fk1275
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk1368, yz_fk40, yz_fk49, yz_fk1333
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk1368, yz_fk40, yz_fk49, yz_fk1275
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk486, yz_fk1, yz_fk58, yz_fk1275
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk486, yz_fk1, yz_fk58, yz_fk368
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk488, yz_fk47, yz_fk370, yz_fk1303
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk488, yz_fk47, yz_fk370, yz_fk404
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk373
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1319, yz_fk794
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1319, yz_fk1369
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk1321, yz_fk1369
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1336], yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1370], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1337],
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1256],
        yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1337], yz_eP 0 [yz_fk760],
        yz_eN (-1), yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk1370],
        yz_eP 0 [yz_fk1370], yz_eP 0 [yz_fk490], yz_eP 0 [yz_fk490],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1268], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1256],
        yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1329], yz_eP 0 [yz_fk1329],
        yz_eP 0 [yz_fk1274], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1275],
        yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk492],
        yz_eP 0 [yz_fk492], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk55],
        yz_eP 0 [yz_fk55], yz_eN (-1), yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk493],
        yz_eP 0 [yz_fk493], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1311],
        yz_eP 0 [yz_fk1280], yz_eP 0 [yz_fk1312], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1332],
        yz_eP 0 [yz_fk1332], yz_eP 0 [yz_fk59], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n106_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1156, yz_fk1371, yz_fk48, yz_fk1372
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1314, yz_fk60, yz_fk49, yz_fk1373
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1314, yz_fk60, yz_fk49, yz_fk1374
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk486, yz_fk1, yz_fk58, yz_fk1275
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk486, yz_fk1, yz_fk58, yz_fk368
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk1347, yz_fk58, yz_fk1258
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1375
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1376
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1376
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1376
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk488, yz_fk47, yz_fk370, yz_fk1303
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk488, yz_fk47, yz_fk370, yz_fk404
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1376
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk1377
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk373
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1319, yz_fk794
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1375
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1376
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1376
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk1321, yz_fk1352
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1378],
        yz_eP 0 [yz_fk1378], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk1379], yz_eP 0 [yz_fk1380], yz_eP 0 [yz_fk1381],
        yz_eP 0 [yz_fk1380], yz_eP 0 [yz_fk970], yz_eP 0 [yz_fk1376],
        yz_eP 0 [yz_fk1376], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1382], yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk1256],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1376],
        yz_eP 0 [yz_fk1376], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk490], yz_eP 0 [yz_fk490],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1268], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk1382], yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk1256],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk975],
        yz_eP 0 [yz_fk1383], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1329], yz_eP 0 [yz_fk1329], yz_eP 0 [yz_fk1274],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1275], yz_eP 0 [yz_fk51],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk492], yz_eP 0 [yz_fk492],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55],
        yz_eN (-1), yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk493],
        yz_eP 0 [yz_fk493], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1311],
        yz_eP 0 [yz_fk1280], yz_eP 0 [yz_fk1312], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk1384],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1385], yz_eN (-1),
        yz_eP 0 [yz_fk1332], yz_eP 0 [yz_fk1332], yz_eP 0 [yz_fk59],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n106 : BndCert :=
  (.branch (.pos ⟨3, 1, (-1)⟩)
  yz_n106_leaf1
  yz_n106_leaf2)

/-- Defining equation for `yz_n106`. -/
lemma yz_n106_def : yz_n106 =
  (.branch (.pos ⟨3, 1, (-1)⟩)
  yz_n106_leaf1
  yz_n106_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n107 : BndCert :=
  (.branch (.pos ⟨2, (-1), 0⟩)
    yz_n105
    yz_n106)

/-- Defining equation for `yz_n107`. -/
lemma yz_n107_def : yz_n107 =
  (.branch (.pos ⟨2, (-1), 0⟩)
    yz_n105
    yz_n106) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n108_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk1386, yz_fk58, yz_fk1258
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1387
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1218
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk1388
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk1389
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk373
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1387
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1218
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_eP 0 [yz_fk1314], yz_eP 0 [yz_fk1314], yz_eP 0 [yz_fk1314],
        yz_eP 0 [yz_fk1314], yz_eP 0 [yz_fk1314], yz_eP 0 [yz_fk1314],
        yz_eP 0 [yz_fk1314], yz_eP 0 [yz_fk1314], yz_eP 0 [yz_fk1314],
        yz_eP 0 [yz_fk1314], yz_eP 0 [yz_fk1314], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1390], yz_eP 0 [yz_fk1227],
        yz_eP 0 [yz_fk1391], yz_eP 0 [yz_fk1392], yz_eP 0 [yz_fk1256],
        yz_eP 0 [yz_fk1256], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1228],
        yz_eN (-1), yz_eP 0 [yz_fk1218], yz_eP 0 [yz_fk1218],
        yz_eP 0 [yz_fk1230], yz_eP 0 [yz_fk1230], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk65], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1268], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk1390],
        yz_eP 0 [yz_fk1227], yz_eP 0 [yz_fk1391], yz_eP 0 [yz_fk1392],
        yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk1256], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1228], yz_eN (-1), yz_eP 0 [yz_fk1393],
        yz_eP 0 [yz_fk1393], yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1270],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1228],
        yz_eP 0 [yz_fk1272], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1329],
        yz_eP 0 [yz_fk1329], yz_eP 0 [yz_fk1274], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1275], yz_eP 0 [yz_fk51], yz_eN (-1),
        yz_eP 0 [yz_fk1228], yz_eP 0 [yz_fk1394], yz_eP 0 [yz_fk65],
        yz_eP 0 [yz_fk1228], yz_eN (-1), yz_eP 0 [yz_fk55],
        yz_eP 0 [yz_fk55], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1395], yz_eP 0 [yz_fk1279], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk1280], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eN (-1),
        yz_eP 0 [yz_fk1228], yz_eN (-1), yz_eP 0 [yz_fk1396], yz_eN (-1),
        yz_eP 0 [yz_fk1332], yz_eP 0 [yz_fk1332], yz_eP 0 [yz_fk59],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n108 : BndCert :=
  (.branch (.pos ⟨0, 3, (-1)⟩)
  yz_n107
  yz_n108_leaf2)

/-- Defining equation for `yz_n108`. -/
lemma yz_n108_def : yz_n108 =
  (.branch (.pos ⟨0, 3, (-1)⟩)
  yz_n107
  yz_n108_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n109 : BndCert :=
  (.branch (.pos ⟨0, (-3), 1⟩)
    yz_n103
    yz_n108)

/-- Defining equation for `yz_n109`. -/
lemma yz_n109_def : yz_n109 =
  (.branch (.pos ⟨0, (-3), 1⟩)
    yz_n103
    yz_n108) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n110 : BndCert :=
  (.branch (.pos ⟨(-2), 1, 0⟩)
    yz_n101
    yz_n109)

/-- Defining equation for `yz_n110`. -/
lemma yz_n110_def : yz_n110 =
  (.branch (.pos ⟨(-2), 1, 0⟩)
    yz_n101
    yz_n109) := rfl

end Papers.arxiv_2410_15329
