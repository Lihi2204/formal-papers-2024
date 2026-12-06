module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs

/-!
# Algorithm 1 Kernel-Checked Certificate Part 34 (`8450 ≤ b ≤ 8769`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`8450 ≤ b ≤ 8769`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_132 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8450 (packHex 0 [
                0x2000000000000000d9349d,
                0x16f2d0a2050ef5f029800c5c2302000216bae056be1401be]))
              (.leaf 8451 (packHex 0 [
                0x100000000000000071d0ee,
                0x68dbe4707bdc7f502b400d462301001467aa42e5f9478afc])))
            (.node
              (.leaf 8452 0x2ff5f1ae970423dc0)
              (.leaf 8453 0x100062615e4155fc64d8a)))
          (.node
            (.node
              (.leaf 8454 (packHex 0 [
                0x8000000000000218e35d9c0b,
                0xd43ce0324781876083e054dc4381000f4067ff371b0002d4]))
              (.leaf 8455 (packHex 0 [
                0x200000,
                0x642d609ee497316e901e88171301778131b007020,
                0xa5ffad61162ba7fbac0001741820012411aeee74cfaca3e])))
            (.node
              (.leaf 8456 (packHex 0 [
                0x60000000000f5baa2c2caf41c4bdbf230e,
                0x8f2a0471078fa2480a0000000000002c2273b979ad8c450,
                0x510351e1981ac00ef5f0e1000000000000000042a3d86914,
                0x8feb40be4c050800ecd0a0c000110b537e9a7a9da580007,
                0x5030600432c68e921fbdea99410600210fce8dacddea5f36]))
              (.leaf 8457 0x6260828fa08f5fa8a))))
        (.node
          (.node
            (.node
              (.leaf 8458 0x5940e57253551bf9c)
              (.leaf 8459 (packHex 0 [
                0x80000000000004d77f1a477f,
                0x7ce4fe3a35d3879088a059f283810003deca8adf94868c34])))
            (.node
              (.leaf 8460 (packHex 0 [
                0x14000000000001db8c04924b3496763,
                0x6813ec229c35802f8328e20000000000000004376b5528b8,
                0xdb28b85ff7408c00254e0c1801e864a5afef592c8d88000e,
                0xa440c0014951001c2813a911010a0002270613a628780640]))
              (.leaf 8461 0x100db25148d9d23bff5d8)))
          (.node
            (.node
              (.leaf 8462 (packHex 0 [
                0x140000,
                0x71542bcecd9f7241452259678c890d6112dbb72020,
                0xc4d93628feee75ea0d8b7481e800bc07181,
                0x85ba7e09f44f6b2b88120003a9080800581f36061cb703cd,
                0x982040000901b134b5b5f585408500043c187dc5a2fcf53c]))
              (.leaf 8463 (packHex 0 [
                0x24000000000010bc66abd7f4,
                0x8f25ad4667f1e46a896e0a86fe20400000000000005b4a0d,
                0xb3afb90aaf50f526386506a403b3a8387000000000000000,
                0x86fea87e8b258f8ffe00b025600a69c3061c91517ccd781e,
                0x8229f600d2001d4a2850024dfdeb0de06762c6e000293102,
                0x803d8ab8b8a51d935559000039861400998d5ae39983c179,
                0x2820a000e62ef0c05e74d348c08900045bf7a48fc1943f06])))
            (.node
              (.leaf 8464 0)
              (.leaf 8465 (packHex 0 [
                0x100000000000001,
                0x3a3095f8fbfe88165e2c5761941a980ecf10e1864fcccac2,
                0xeac3157cb980348007528a1401c899597fcaf7904d800001,
                0xcc30a00125f0ec994bfa1357408900027e4925909bb048c8]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8466 (packHex 0 [
                0xa0000000000642047f6164914f344a,
                0xab7884e4486b1096e9e101000000000000004cb08005ca95,
                0x122ab20d24c0f4005e090c0c00eb7230a3dc2b3b8140001d,
                0x4c404001beb5c8e33d49374c4105000d9da14cc2bbd54482]))
              (.leaf 8467 0x1bd41d4d29b5397122))
            (.node
              (.leaf 8468 (packHex 0 [
                0x14000000000004ad92a260d807e27eb,
                0xc8dc6a29c35882f8ad0e20000000000000001d1081744bb,
                0x33b1a58a5ac08c0025528c180145cc7a8d062ea63048000e,
                0xa440c0042145c844e164a168c10a0002a6121d38e3aed1ac]))
              (.leaf 8469 0x10002e9e1044360157cca)))
          (.node
            (.node
              (.leaf 8470 (packHex 0 [
                0x103495,
                0x51bbc04a045a37a00ca001b6e28100022785d9601d7376b0]))
              (.leaf 8471 0x284a0ab6223269e82))
            (.node
              (.leaf 8472 (packHex 0 [
                0xa0000000000000,
                0xb48e351b99925b97a6fcbba1981ac00efac0e111d058cc8c,
                0xfeca2e54c60050800ed08a0c0105a52ac3be151d4ee80007,
                0x50306003a92e5df51d58382441050004fa35c729c11121fe]))
              (.leaf 8473 (packHex 0 [
                0x60000000000003581d8b1acb8dc4f,
                0xe3e511a1d4209814d088e080200cf931828ccef9a980017,
                0x1040200070c1ead4f024f3940083003fe9aa47cee9c590b8])))))
        (.node
          (.node
            (.node
              (.leaf 8474 0x93e6982ab3428c0e2)
              (.leaf 8475 (packHex 0 [
                0x200000,
                0x1115180a8a5c096533a2357ccf22836284cead48020,
                0x2319c46997c1f391e40002ea1820004bc96065f440cdb66])))
            (.node
              (.leaf 8476 0x10007e22913a3739a8916)
              (.leaf 8477 0x200020cb1cca7be510370)))
          (.node
            (.node
              (.leaf 8478 (packHex 0 [
                0x10000000000000004a85c3,
                0xedfd0d91e70c443027a00b79e301000292c47e9fdb80bd94]))
              (.leaf 8479 (packHex 0 [
                0x200000,
                0x43cd6a841446215b6c1f6767f19e241c2724788020,
                0x7687230e682b57f540002141820045cab6db8752229c06])))
            (.node
              (.leaf 8480 (packHex 0 [
                0xc00000000000cb302b046f818ee0d,
                0x75ddeda22e43df03ca1b0e10197b61bb53036735ee98002f,
                0xc406001045c40b303fffb30c1060008e02a030e99ea336a]))
              (.leaf 8481 0xb2600e9cde7634bde))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8482 0x4a9c3b706e215a0b8)
              (.leaf 8483 (packHex 0 [
                0x200000,
                0x87e1431d757d538c96cf4470d40e240836487020,
                0xd866dbb05b6db8dc40000f41820003bd4686cbfa06eed0])))
            (.node
              (.leaf 8484 (packHex 0 [
                0x20,
                0x3961c415fe1c3625b8000ab2201000d80fa88e9efbf42aa]))
              (.leaf 8485 0x100021543349e55d83482)))
          (.node
            (.node
              (.leaf 8486 0x472e7efe9aa718060)
              (.leaf 8487 (packHex 0 [
                0x180000000000,
                0x10b63607d56a2f33db14d5e2444050303ab931c28000000,
                0x2bdafd079ed4e102a116f812a00528f182009853,
                0x574a0d5f1bfa920003a0880c003bde4f4ca8b3db67680002,
                0x8c30600225c5a3e4ed58db5f4086000427303c08fd1f18be])))
            (.node
              (.leaf 8488 0x1000395ff6816039db35c)
              (.leaf 8489 (packHex 0 [
                0x1165c7,
                0xf9ca7cee5e73f5601340037422810048b27d4560e479f856])))))
        (.node
          (.node
            (.node
              (.leaf 8490 (packHex 0 [
                0x8000000000009d8144aff1473a97e6,
                0x4a7b76632044b04808a100c0000000000000005cc6ccbbaa,
                0x2ab678c641c06b8017fc0a08001af1ca800926df9d480003,
                0xfc3040028e6b411601ca553fc0840002ca1ccd86eb437c32]))
              (.leaf 8491 0xfb642db81521a1dca))
            (.node
              (.leaf 8492 (packHex 0 [
                0x20000000000000114e9fb0,
                0xb06fa67805f01fd02ba00d73a3020004eadcae1e9f828128]))
              (.leaf 8493 (packHex 0 [
                0x40000000000000002d8d374ce52449e8adfc2030c00a2,
                0xa45020003f192259c67d2f1701020002a8a94aebe28aa3fe]))))
          (.node
            (.node
              (.leaf 8494 0x27be66306d0fcb37a)
              (.leaf 8495 (packHex 0 [
                0x100000000000000bba1f48,
                0x249ff7fc03f56210512025c5830100784f1c8ff4584aa8ae])))
            (.node
              (.leaf 8496 (packHex 0 [
                0x600000000000024a3bca8ca112073,
                0xebaae3c21981af80f2e80e08009480c0213174d771700012,
                0xb040200007df93b7075af39fc0830003f58f870a8f53f2e2]))
              (.leaf 8497 0x7771de3392807c7fa)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8498 (packHex 0 [
                0x300000000001462221bf166a0afc20aa3,
                0x64cf21032dc454d0c80423602151dafadb3a91e402000051,
                0xa450200082fecdc6dfc0575a81030002fb26e659d8340102]))
              (.leaf 8499 (packHex 0 [
                0x1000000000000000937da8,
                0x5415abaab80c8d702e200eb9a3010003bc3b3dc920a609c6])))
            (.node
              (.leaf 8500 0x1000de8e88b6b549ab8ea)
              (.leaf 8501 (packHex 0 [
                0x60000000000000024c29c1,
                0xc14cb423aa2c397027c00b7c230700020a5f5eca68a78400]))))
          (.node
            (.node
              (.leaf 8502 (packHex 0 [
                0x200000,
                0xe4665f4f6e2552336583fa07198235c25d1848020,
                0x6be9ae5897517783fc00020a1820003829024e0a52f9c7a]))
              (.leaf 8503 (packHex 0 [
                0x400000000000000321e3b81e8ac368ddba6c605ec01ed,
                0x586020002206f49b2a4258704102001c9ea2c16d090498b4])))
            (.node
              (.leaf 8504 (packHex 0 [
                0x800000000000288d4766b295,
                0x77f8e3c65c1b87d08e80607ea381000abe34e843d669abda]))
              (.leaf 8505 (packHex 0 [
                0xc000000000000031de212befcd,
                0xb64a750fadc11980771f8c08001710a56bf127672ab8000b,
                0x9c40400091e863990d582fa3c08300045dfcf6f83bc35958])))))
        (.node
          (.node
            (.node
              (.leaf 8506 0x62be8f9262d09fdb2)
              (.leaf 8507 (packHex 0 [
                0x20,
                0x6e8901d3360dbb532c000a262010009c65e35f44fb67936])))
            (.node
              (.leaf 8508 (packHex 0 [
                0x300000000002d406fd0881c53a0dc9b46,
                0x7aab24439e455fcc080415a337b5c8756e64247c0230005e,
                0x44502000a3a6535021b1831781030009800fbffb66e845b0]))
              (.leaf 8509 0x5780a30c457b15480)))
          (.node
            (.node
              (.leaf 8510 (packHex 0 [
                0x1c000000000022266dabcb17a76506f80281f46,
                0x882f084f821c30000000000000080323abcec2db904847b,
                0x73822f00eb6c182b0cb59bfb6f56b08a0260095001a0d142,
                0x149454981f7b8a00ca0001708810002bd6a19811056aff,
                0x402080003895850775146901408700028d49f85607f76efe]))
              (.leaf 8511 (packHex 0 [
                0x8000000000000f1ceaec7d15,
                0xbe943b3deba788b0a5807be3c38100043bb3124c1112387e])))
            (.node
              (.leaf 8512 (packHex 0 [
                0x20772d,
                0x6cdf275206350d600c40019de283000503fb0ea1eabefb52]))
              (.leaf 8513 0x21266f39b5ff08036))))))

/-- Kernel-checked Algorithm 1 certificate for `8450 ≤ b ≤ 8513`. -/
theorem certChunk_132_ok : ∃ node : CertNode, verifyNode node 8450 8513 = true :=
  ⟨certChunk_132, by decide⟩

private def certChunk_133 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8514 (packHex 0 [
                0x10ba7f,
                0x48599fd9b11db8800fa0026cc281000268fa484365685cac]))
              (.leaf 8515 (packHex 0 [
                0x30000000000028db597f5f76cf0450618,
                0xb2511b426f02c63e08040e7680ed698a9b1ea57001ac003c,
                0xa8502005c70110dd1f6806384103000f5b9b183cceacd7d6])))
            (.node
              (.leaf 8516 0x10009ab4ca8c81db76248)
              (.leaf 8517 (packHex 0 [
                0x800000000000607b35f747ac571bf6,
                0x16751d62e83e483d2f60e0c000000000000000a887839ec7,
                0x8b14ba83b5c0640015380a080061a882f688bb9830c80003,
                0xac30400061071dd7ef3a95fc0084000602cb8bc25bcd1610]))))
          (.node
            (.node
              (.leaf 8518 (packHex 0 [
                0x80000000000066b7f59c5445,
                0x9bc7010519d8be10161027d238100052b88fe56ee088112]))
              (.leaf 8519 (packHex 0 [
                0x400,
                0x1d968841cda3594817064fa0a6404eb106020,
                0xc6e21611f5b44bb1c0000bc182000ebcef9f0b3b8058ac])))
            (.node
              (.leaf 8520 (packHex 0 [
                0x80000000000003,
                0x6284e0ce4b8c38fa6937f9a1ec2320178ed0e0c5764093d2,
                0xdc5bc6ca008041000a5f0a080081d5e4730fce45a3e80002,
                0x48304003620ae665f3e02d84408400058585259f8de0ea20]))
              (.leaf 8521 0x278f0733a0df3e8de))))
        (.node
          (.node
            (.node
              (.leaf 8522 (packHex 0 [
                0x100000000000000929929fe62,
                0x72b11a9dbcd886706cc03d87e3820002c2eac5e177b7bc18]))
              (.leaf 8523 (packHex 0 [
                0x200000,
                0x96ff384ad96171984496a08ff1f42f083cccb08020,
                0xebe18913deba9869c0002961820002f69786b414a5a2c0])))
            (.node
              (.leaf 8524 0x22fc3749868b12644)
              (.leaf 8525 (packHex 0 [
                0xd1cc4bf0092aa87e8ede802b00084,
                0x9c50a001ad046892b66c9728010800027ba86c713934da98]))))
          (.node
            (.node
              (.leaf 8526 (packHex 0 [
                0x106321,
                0x304e2c18675a26e00ee0023c628100093d7e87ca3c4e4b60]))
              (.leaf 8527 0x4a03bff0e4fe915b8))
            (.node
              (.leaf 8528 (packHex 0 [
                0x4000000000000001998f0d3ac0e919e73c5ca05e001e7,
                0x54602002d9e3527cbf41c106c10201219724282939913374]))
              (.leaf 8529 0x2b90fafdbd94b9704)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8530 (packHex 0 [
                0x40,
                0x10e18b14d04265096b4000a042030006a7d2b9b36e15a4ba]))
              (.leaf 8531 (packHex 0 [
                0x1000000000000000315536,
                0x7336851708d13a5021a008b4830100020d21feea6d8cfcec])))
            (.node
              (.leaf 8532 (packHex 0 [
                0xc0000000000000162da51a5f97,
                0xa539d4e0bac0fb0062938c0800530963299bb873e8e8000a,
                0x3c404001941371710447c2ccc083000616a5d3fe0b564ea2]))
              (.leaf 8533 0x20003100044ef212c9a4a)))
          (.node
            (.node
              (.leaf 8534 (packHex 0 [
                0x20,
                0x33a273a862dbf403f00003ac18100024265bf0c15dc8212]))
              (.leaf 8535 (packHex 0 [
                0x20,
                0x296d708a756ff2a482c0013e0201000248651ef71ebd540e])))
            (.node
              (.leaf 8536 (packHex 0 [
                0x140000,
                0x9f303138d5086a48dba6c7785c970f5317a4752020,
                0x28a150eb12a2eb7b684a53822000e13d181,
                0x80c34a5e5c2ffeb65fb100043088080056d1e5d950afb1d9,
                0xb020400192fe507b080341158085000a3cc7d9f6533f2696]))
              (.leaf 8537 0x7ec56db28de73751a))))
        (.node
          (.node
            (.node
              (.leaf 8538 (packHex 0 [
                0x8000000000005396d4ff5dc0937523,
                0xd97a6c639853c8644be100c00000000000000120f6ccfda0,
                0xeb0d414c33407c801ebc8a080059b697deb06ec1f4580004,
                0xb4304000b474fa6421c3dd674084000431cc872799ca4e80]))
              (.leaf 8539 (packHex 0 [
                0x103acf,
                0x1db845a3c5f4f4a00d8001e7428100034a30f8a35a73b206])))
            (.node
              (.leaf 8540 (packHex 0 [
                0x8000000000000005ba7475f3707d0e14d93a60704028d,
                0x606060052da999b4dbbc18d641050006560c7c92c793aedc]))
              (.leaf 8541 0x200461179556686cbfff2)))
          (.node
            (.node
              (.leaf 8542 0x5cbe4052ca030ceba)
              (.leaf 8543 (packHex 0 [
                0xc00000000000006f24ef5663e0,
                0x4db7dce150c16980b4d40c08001823a600507b0e7aa8000f,
                0x58404000d713c940f56b7bb8408300031a9620516e4d1252])))
            (.node
              (.leaf 8544 (packHex 0 [
                0x2040fb,
                0x85cbf5415d8bba800e00020ae2830004f3384081764bbf30]))
              (.leaf 8545 (packHex 0 [
                0x400000,
                0x276f4e162862158e475ba654b11e15a010abac7040,
                0x29dc746e41fe96f21000015a18400035568e8456109ee50])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8546 (packHex 0 [
                0x6000000000000245298a6431e3425,
                0x746861be1c01e9012b020e080592b306bd94e904a3380015,
                0x74404001a73ba6aef7b22988c08300047e7a7fe593e8abda]))
              (.leaf 8547 (packHex 0 [
                0x140000000000,
                0x2a320a063d68f8127bed0d4c17580befd0c10788d32c79,
                0x1cfc06028b8048000c598a0c00dd5db320744c3edf280006,
                0x6030600025e8d137c7d69162410500048030d774ec785182])))
            (.node
              (.leaf 8548 0x206fb58405c62c77a)
              (.leaf 8549 (packHex 0 [
                0x10000000000000001144e2,
                0x6e01048054c7d07011e00310c28100167a63a19e583c9c50]))))
          (.node
            (.node
              (.leaf 8550 (packHex 0 [
                0xc0000000000000118e355f0d81,
                0x96d8d69307c0ea0057768c08009aba47b171108b31e00009,
                0x74404000722b86cc17261487c083000af79fab2c6c6b7368]))
              (.leaf 8551 0x52e377d9410d06f56))
            (.node
              (.leaf 8552 (packHex 0 [
                0x400000,
                0x157bd8a74482fd063379101b0e60fdc09ef307040,
                0x61823edb5d4045d1c00010c18400024bdc5f2a656616c4]))
              (.leaf 8553 0x3d65a72ab5cba4568))))
        (.node
          (.node
            (.node
              (.leaf 8554 (packHex 0 [
                0x10000000000000038cf9cf,
                0x3c4be6f591f97d043e01c1903010002033f8b398044e1d4]))
              (.leaf 8555 (packHex 0 [
                0x20000000,
                0xf81f4da448ca15c9e4af6982cd01645d18180dad4,
                0x977df915968340005e90808003b35c01a491c0864e80001,
                0x90304001559ed90ee8b0b091c0840002414bb776cdeb4f5a])))
            (.node
              (.leaf 8556 (packHex 0 [
                0x200000000000463ca4a785b0d96c95ce30e67c7,
                0x8a270be70f20380000000000001617231a72a31d1b4ee38,
                0x1986006380350e03860000000000000012a6280eb55c4df3,
                0x7aee2901e800763e28500d624f5e886d96dcd8a00083c102,
                0x13fe044ec346966ef000092861000053fef528e51d932,
                0xb82080021d7e7579255488764088000277c74c12b7829460]))
              (.leaf 8557 (packHex 0 [
                0x100000000000000050baab,
                0x674e696be81030901e80076e42810002d2cb044fc861ceba]))))
          (.node
            (.node
              (.leaf 8558 (packHex 0 [
                0x100000000000000125c2c7,
                0x24e5ed7371e4fc90372013d1230100045c0cfe319e48505a]))
              (.leaf 8559 0x4b5ce3ae23fc33518))
            (.node
              (.leaf 8560 (packHex 0 [
                0x20,
                0x15faf22d523de4cdc2c0012e6201000361983897acb1ef2c]))
              (.leaf 8561 0x56b9771d2f04671c6)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8562 (packHex 0 [
                0x80000000000001b2e5ad29c8,
                0xf34cdb945a0386c074004477a3810003bfb723ee1e604066]))
              (.leaf 8563 0x1735707c98604d3736))
            (.node
              (.leaf 8564 0x1000434034455f70e7392)
              (.leaf 8565 (packHex 0 [
                0x18000000000000982d6574ce3,
                0xc27b5ebcd0178770858056922383000426254357c08a9ade]))))
          (.node
            (.node
              (.leaf 8566 0x177c4f225e0d40493a)
              (.leaf 8567 (packHex 0 [
                0x20,
                0x19f1a481f335cf88cc00062620100046fb5ad5803ae859e])))
            (.node
              (.leaf 8568 (packHex 0 [
                0x20,
                0x191190b5bfe5a1dc6beb7778276011fc3181,
                0x843077e9c7a059efd1ab000509080800bc9f7490ef15c7a7,
                0xd02040002e85dcd9a015f48a408400032f36c40930e3a320]))
              (.leaf 8569 (packHex 0 [
                0x400000000000000028f4b62eba566ff5628da038c00d1,
                0xbc5020005de7750445f8d2ed4102000c8ea625453a0c6a6a])))))
        (.node
          (.node
            (.node
              (.leaf 8570 0x10004c3eba5b7cff75e7a)
              (.leaf 8571 (packHex 0 [
                0x200000,
                0x7ac8c55bd8c7d8e6e21c721f13e18f01521887020,
                0x4c018ac58c249c3e6c0001861820004e5b657447cf4ef66])))
            (.node
              (.leaf 8572 0x10002f9a75f0b5642c84e)
              (.leaf 8573 0x30003a4b819ccc9d9e6b8)))
          (.node
            (.node
              (.leaf 8574 0x5ba0476cfa866c518)
              (.leaf 8575 0x3ab568fb58300cc95e))
            (.node
              (.leaf 8576 0x100090506ab572447d0b6)
              (.leaf 8577 0x25c4d45efa68eb4d8))))))

/-- Kernel-checked Algorithm 1 certificate for `8514 ≤ b ≤ 8577`. -/
theorem certChunk_133_ok : ∃ node : CertNode, verifyNode node 8514 8577 = true :=
  ⟨certChunk_133, by decide⟩

private def certChunk_134 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8578 (packHex 0 [
                0x20,
                0x207552a767f7b0594c0004141810005133f492086c80f40]))
              (.leaf 8579 (packHex 0 [
                0x80000000000395d9ab5efe2a,
                0x35ae0eba7d278d81322158f5a4010002b6ccdc095cdd3dda])))
            (.node
              (.leaf 8580 (packHex 0 [
                0x80000000000008,
                0xe126154bf6ed9a8054e010621c27e01d1ec8e0c148423bfa,
                0xcdc2b9e7bf8047800c278a08000a50d7891c143246600002,
                0x883040018055609db09ccc02c084000676279b6a4a211c18]))
              (.leaf 8581 (packHex 0 [
                0x10000000000000240b4b82ba7,
                0xef1435aaf82485f061a0335e83820005b5197ba411deebbe]))))
          (.node
            (.node
              (.leaf 8582 (packHex 0 [
                0x200000,
                0xbf8af9f64ee84bf3a6e075f0de0f180928587020,
                0x126ea7e9cc94ca34700001001820005193d16ad192efb22]))
              (.leaf 8583 0x26ac7d0a4634976da))
            (.node
              (.leaf 8584 0x10002d409f00d9a7dcb82)
              (.leaf 8585 (packHex 0 [
                0x400000000000000035acd354fb8caed5e12be038800d0,
                0x3c502001096d4d3bfb456078c1020003582e2b1ea4981faa])))))
        (.node
          (.node
            (.node
              (.leaf 8586 (packHex 0 [
                0x40000000000000014166596c2ade9f10ac9be04300114,
                0xb0602005a5b55aaccc82754fc1020008e2b57a77fde5161e]))
              (.leaf 8587 (packHex 0 [
                0x1c000000000002ccf06ae948a2e696e613ed0c4,
                0x885800449231c30000000000000011c6e5ffc975517d9856,
                0x8b818d00856c1828320fd74ad3737a9eb060070001039142,
                0xe964752c36c6b207d0000fc86100053146c9d7e6a6e17,
                0x682080003cf9c533d03c0e52808700026908250e06cf2bb6])))
            (.node
              (.leaf 8588 (packHex 0 [
                0x400000,
                0x1e6308f6d30fae779a022ba90da0ec008cf887040,
                0x183e392b4c9ad7d1400000fc1840002eeb2dd64b9d7e906]))
              (.leaf 8589 (packHex 0 [
                0x20,
                0xf3c0f46959ca92ceb80003361810004b669ce9d7f1340e2]))))
          (.node
            (.node
              (.leaf 8590 0x4815b157ba42ffeb6)
              (.leaf 8591 (packHex 0 [
                0x8000000000003e926a5ad440,
                0xbdf23d83f4c08910afc088df23810007b962256d3d256c32])))
            (.node
              (.leaf 8592 (packHex 0 [
                0x400000000000001fefe9434a74d5500cbb76e08940391,
                0x186020012fdc92e6fe5ff8140102000407cd4b697cee7fee]))
              (.leaf 8593 0x2cd2f165aca357fa8)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8594 (packHex 0 [
                0x800000000002560c8f7bae0e,
                0xb53e47f18bb08da137c163a204010002ff8f8c73dfb7cc42]))
              (.leaf 8595 (packHex 0 [
                0x200000,
                0x7916fdac664b381be98b6353124164c1186b07020,
                0x4e99757d9721beb040001641820002dfbaf0045a875272])))
            (.node
              (.leaf 8596 0x2551b060ee21eb456)
              (.leaf 8597 (packHex 0 [
                0x963f9148fd12c0d070c1802b40085,
                0x6c50600155867d339741ed2c810500053369438ebf0f5f08]))))
          (.node
            (.node
              (.leaf 8598 (packHex 0 [
                0x104091,
                0xd21c3e59913330a00c8001b1a28100088344eaf3b1960a7a]))
              (.leaf 8599 0x6f0b4fd38db936c02))
            (.node
              (.leaf 8600 (packHex 0 [
                0x4000000000000022988654c9fd55c17653b1e08fc03db,
                0xf4602000894e357acc9cc4644102000478a3913205e5df0e]))
              (.leaf 8601 (packHex 0 [
                0x200000,
                0x111242ff3f4c5b78bd4abd4ff1621d001b2a4c7020,
                0x909ba3b59811c35f40001ba1820006fc8f7b81629c42b4])))))
        (.node
          (.node
            (.node
              (.leaf 8602 (packHex 0 [
                0x20,
                0xe9e93b3d977b77500003ce1810003699d5db41f4f322a]))
              (.leaf 8603 (packHex 0 [
                0x80000000000015,
                0x20ff8e6b078c4acae14618629034182d7078e0e0cf8753b4,
                0xfe97cbac9780570010f78a08002e4e488aa4d92887980003,
                0x28304000d24387d853a0456c408400031a22bb57f0afb242])))
            (.node
              (.leaf 8604 (packHex 0 [
                0x126732,
                0xb952a36d8804640114002e34281000aa5ebcdd1ebcd3aea]))
              (.leaf 8605 (packHex 0 [
                0x3000000000016d79c79a462972dc3b5fd,
                0xc32d20a31dc43039c804420525028f5595aef34401fc004f,
                0xc8502001876489219abb84db810300020b17f81592d82686]))))
          (.node
            (.node
              (.leaf 8606 (packHex 0 [
                0x800000000001838822e3bfb0,
                0xa8c1ba0d78728fa177a1e5404401000ac026a6da918cb4f2]))
              (.leaf 8607 (packHex 0 [
                0x200000,
                0xece22d143b989bd5b8c48e26b1f22ec43c41cc8020,
                0x158ad16fe471bee3640002941820009433ba1ddb359ffb4])))
            (.node
              (.leaf 8608 (packHex 0 [
                0x10000000000057091457badd6,
                0x12bfa39696308e21470180f7640200057593b6bdd5564d76]))
              (.leaf 8609 0xd8bd8fb6b05f71d50))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8610 (packHex 0 [
                0xc00000000000000a8a69ab6483,
                0x4e374dbc5bc0c48041690c08003a070f72727c66f2e80007,
                0xc8304000b4bad55eb4d611e700830007e7e54aee9ed51f56]))
              (.leaf 8611 0x3fee299d883c600c8))
            (.node
              (.leaf 8612 (packHex 0 [
                0x10000000000293e6b739abd9b645c9b,
                0xb3af82e48c7498adf5c101800000000000000194c10cd1a5,
                0xceeed311ddc0a0002e708c10007463451d6540a290680006,
                0x303080021e737868751fca550088000351a89be0b7d0bef2]))
              (.leaf 8613 (packHex 0 [
                0x80000000000000,
                0x4cd61cc86e2695e56c30e6617817e00c65e8e0c3a2a94e2a,
                0x64d8b9198580308006678a08002bf6eb26eba85a4de80001,
                0xa43040005977d8aa018df4cac0840003f5f867b51f8761da]))))
          (.node
            (.node
              (.leaf 8614 0x241c2f9f9e4b65c1e)
              (.leaf 8615 (packHex 0 [
                0x100000000000000078baa3,
                0x26ecc53e8d354b702e200eb8e301000403d79366fa6fb974])))
            (.node
              (.leaf 8616 (packHex 0 [
                0x20,
                0x1312b201f4bffc4387c000a2a20100044f5caf1420b5bc8e]))
              (.leaf 8617 0x10316b2d5748665f60))))
        (.node
          (.node
            (.node
              (.leaf 8618 (packHex 0 [
                0xe0000000000f285,
                0x807a241a343a189997835648c7460ad69390180000000000,
                0x1dfbfb94ba7b8ecb45574b7c35839302174d1c28000000,
                0xcdc5cde53f497f9168cd80e10033a31420059d1,
                0xfe32b34d745ab00027d880c00047c7005d8f2dd9b680001,
                0xec308000f2cfb874c153c71340870006d0af08da326dd6c6]))
              (.leaf 8619 (packHex 0 [
                0x20,
                0x41e6b49b55dfcfe6d40008a02010003e21339dff001cbce])))
            (.node
              (.leaf 8620 (packHex 0 [
                0x10000000000000001723c9,
                0x9d23a1ef0ebcfdf015800422a281001518104091a3a18662]))
              (.leaf 8621 (packHex 0 [
                0x30000000000000162a0e51,
                0x45f66bf71fbf87304de02349830300040141fa42b9237748]))))
          (.node
            (.node
              (.leaf 8622 (packHex 0 [
                0x10000000000000011e8317,
                0x6e5f0dfc51f137032e01162630100043d6a5e5bbf7d520e]))
              (.leaf 8623 (packHex 0 [
                0x1000000000000000762f37,
                0xb0698533d7560ed028000ba0c30100026b5da60720165868])))
            (.node
              (.leaf 8624 (packHex 0 [
                0x40000000000000006b283d797bc1c8b0cfc3204280111,
                0x446020019117afad6f03af33410200020f1ec5418a572c7a]))
              (.leaf 8625 (packHex 0 [
                0x800000000001e30ce0dee4c0,
                0x1dad140ed3e18e9155619dc2840100084bf1077b83c883fc]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8626 0xb68f41c991b0cd56e)
              (.leaf 8627 0x139aeddde4d3e1e99e))
            (.node
              (.leaf 8628 (packHex 0 [
                0x4000000000000000fae603073238f2eb5f40e06180205,
                0x706020010bd7c1f933cea688010200043010a61fd3e47efc]))
              (.leaf 8629 0x4048e6108f94ce9ea)))
          (.node
            (.node
              (.leaf 8630 (packHex 0 [
                0x200000,
                0x12e1f4c3ba1f5bd70b54ab28313618241403047020,
                0x415f700cc9bb50f5fc00017c1820007688b8f4f08482fe8]))
              (.leaf 8631 (packHex 0 [
                0x600000000000bd604ca48665247f5,
                0x8340d0a2a836f831adc8e08059c7f9b917fe4bee6180029,
                0x2840200048ce0109fb7191838103002d382998f4ba0bc070])))
            (.node
              (.leaf 8632 (packHex 0 [
                0x1368e8,
                0x4874496820f6b5e015600417e2810015f3d0729db64b3466]))
              (.leaf 8633 (packHex 0 [
                0x800000000000017add66d5d9,
                0x201082289f1f86606b203c04a38100047a06abc02ad1179e])))))
        (.node
          (.node
            (.node
              (.leaf 8634 (packHex 0 [
                0x100000000000001076174e,
                0x8e9c05a6e943e1056c02a35e30100051013c50dd74b443a]))
              (.leaf 8635 (packHex 0 [
                0x200000,
                0x2d506d5a2da82d8b00d4192f5f20a32044364188020,
                0x56b097b625e54f6c0002ba182006f06dcda66c485549e])))
            (.node
              (.leaf 8636 (packHex 0 [
                0x400000,
                0x315930b32231241c0593e255110142c0ed50c7040,
                0x4e5dc9bfc8dee8d48000014618400032b2b623d929c1c30]))
              (.leaf 8637 (packHex 0 [
                0x600000,
                0x13130a637bb356d16fd82e4d9d1e22cb837ebcc8060,
                0x237ccc699f6931d98400027c18600104d11c993e33b57d2]))))
          (.node
            (.node
              (.leaf 8638 (packHex 0 [
                0x13f203,
                0xdf5ce4d214adba4013c0039b02810008255256beb5a99452]))
              (.leaf 8639 (packHex 0 [
                0x100000000000000aac3240,
                0x26bffe51d83a63051c0264783010006408eca3ee35d2c96])))
            (.node
              (.leaf 8640 (packHex 0 [
                0xc000000000000005246407099b,
                0x1f4aa679e4c0a98033568c08005a7848b8faf0f7b4280006,
                0xa03040037cfe6b3634b58bef008300023100c4853a1fcf12]))
              (.leaf 8641 0x60eb0ad2021d9de24))))))

/-- Kernel-checked Algorithm 1 certificate for `8578 ≤ b ≤ 8641`. -/
theorem certChunk_134_ok : ∃ node : CertNode, verifyNode node 8578 8641 = true :=
  ⟨certChunk_134, by decide⟩

private def certChunk_135 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8642 (packHex 0 [
                0x214523,
                0x704f76d2e408f5a00dc001f6a28300065fd81acea7ae05a2]))
              (.leaf 8643 (packHex 0 [
                0xa000000000000a36a707ce695c2481,
                0x6a984e61fc246018f730e100000000000000007561b556d1,
                0x27f9515d5ac0670016470a0c00a7372968f84daf90c80009,
                0xf0406002105211e84d578f5941050002926e510660ab4332])))
            (.node
              (.leaf 8644 0x206aec2f449f07ed6)
              (.leaf 8645 (packHex 0 [
                0x24000000000000031e3e92f196d,
                0x340c8559dfc16080ad540c18011f1716ba08c17c3a68000e,
                0xe840c005249aa6cc02d780a8008a00035e34ea5b9a49a21e]))))
          (.node
            (.node
              (.leaf 8646 (packHex 0 [
                0xa0000000000071953b045a59dce38f,
                0x2a048ca34048c04f4779010000000000000003a70a973fce,
                0x6ee326afb8c0b30038258c0c00bcd28f1cb8ed900c580013,
                0xe0406006ea58c6af9a89901fc1050004142503bdc0cf23b2]))
              (.leaf 8647 (packHex 0 [
                0x140000,
                0x224035a752ea32d80e7a45c28c48b0da5137ae02020,
                0x202b22e41401acb45933bd81f000c0d5181,
                0x80e905a8ebd7ae85e9c90003ba0808007399dba3b406d023,
                0x68204000e36b65211eb83d60408500037acd977dbd703162])))
            (.node
              (.leaf 8648 (packHex 0 [
                0x2400000000001126f8e112dc,
                0xd40c092e9b097c6c09980ad5d220400000000000012f382f,
                0x9ee494d3e6cb7499386606be03cbde387000000000000001,
                0xa6009be7e94e5eb0bd129025e00aa4230609e2fc4c316fc4,
                0xbb684600d4001dd2285000839252ccfe3c801be00029c102,
                0x8025a0f970cb3d85f2d900003a86140034e35bd1f4a1ff79,
                0xd820a001b1493f579aaea60180890005641af164f34cbe44]))
              (.leaf 8649 0))))
        (.node
          (.node
            (.node
              (.leaf 8650 (packHex 0 [
                0x100000000000002,
                0x285f010fd92ecc276a4d68e1981af80f2fe8e19029d784d1,
                0x63a4b4fdb880350007750a1400e21fb4cb2f22c3be780001,
                0xd430a00126aaebf18177f099c089005cd9979ab7517a3882]))
              (.leaf 8651 (packHex 0 [
                0xa0000000001085441fad97e66c9576,
                0x12031e64586d289be34901000000000000002bcf7aef39dd,
                0xca592fe0f940f80060700c0c0b6e540ae881d35d5c78001d,
                0xd4406002245ec92f512fd77941050006ac150ab7a9b2cea6])))
            (.node
              (.leaf 8652 (packHex 0 [
                0xa00000000001cb038d24d8e2157197,
                0x5e7254a34048c84f50e10100000000000000060193c339c2,
                0xaf076a547bc0b300382a8c0c01735f0315fe3311f9280013,
                0xe040400047329296d57b23dc81050002bc02d4e3f6f95cbe]))
              (.leaf 8653 (packHex 0 [
                0xc0,
                0x60ecd3ff4134743afc00077420a00032d37f0b7d1330382]))))
          (.node
            (.node
              (.leaf 8654 0x6f9213df0711790af2)
              (.leaf 8655 (packHex 0 [
                0xa00000000000046e320b15259822e8,
                0xcce27961fc246018fd18e10000000000000000ec5ac93e6a,
                0xec1e0ca55d406700164b0a0c003fc22b1d4e08dfc5780009,
                0xf04060018cb57b5155b25eba810500030493e3d2f09338e8])))
            (.node
              (.leaf 8656 0x32a8c2fcd7850b952)
              (.leaf 8657 0x2a0ba0de3db2c9624)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8658 (packHex 0 [
                0x50434cbadde9f0c2ca64402540067,
                0xe050200096d361d1280408d6810200038f5633757672ddee]))
              (.leaf 8659 0x44214e36e38b71cf0))
            (.node
              (.leaf 8660 (packHex 0 [
                0x200000000000000909ef94,
                0xc59133e4ff9f32904bc021b563020005ec53fe76cbbc0a16]))
              (.leaf 8661 (packHex 0 [
                0x600000,
                0xc8ff9326f61287bd4dc7f9c4d1e22cc8380cf48060,
                0x521bc08744772aff3c00027c1860002446d7a0f5919595a]))))
          (.node
            (.node
              (.leaf 8662 0x2a2c4d4ec0bbf49b8)
              (.leaf 8663 (packHex 0 [
                0x8000000000000290711ea6a2,
                0xaf00592f5b8087107c004c8143810002ec0a1d18bd090ae6])))
            (.node
              (.leaf 8664 (packHex 0 [
                0x200000,
                0x14f95b136723099dafebc3df0be0c1c0655f87020,
                0x99ffba0a31c2b3f600000d6182000fdde2fa7bae675d9e]))
              (.leaf 8665 0xb1e53918f3ad45a8e))))
        (.node
          (.node
            (.node
              (.leaf 8666 (packHex 0 [
                0x8000000000034a08e881e1c7,
                0x4b46266db6598e7150a19422e401004aabd96359941872e2]))
              (.leaf 8667 (packHex 0 [
                0x200000,
                0x137a0206734b929083ff755631541b8818ecfc7020,
                0x7fb1062a3ebe6cad80001a818200029346bedd85b993d4])))
            (.node
              (.leaf 8668 0x10005cd874436ad1559aa)
              (.leaf 8669 0x100046f2a63788cfca8fa)))
          (.node
            (.node
              (.leaf 8670 (packHex 0 [
                0x20,
                0x15eef3f9e2428866b8000340181000de4f3388be994fc86]))
              (.leaf 8671 (packHex 0 [
                0x200000,
                0xae4058394b9d66edcc99ac0b1301788132e087020,
                0x5028f50ede0b5602800017418200062a7aceade00fd49a])))
            (.node
              (.leaf 8672 (packHex 0 [
                0x3000000000009587af1e7222ebbb8717f,
                0x601d1ea2da039cf78804300bc6056bade3c2f75401dc0048,
                0x445020000bfadedc036c3d63010300028b69d01192ed59be]))
              (.leaf 8673 (packHex 0 [
                0x1fb18e,
                0x28d62b2496d51ec01cc006b9628100030327151d59ce0eca])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8674 0xbf03e672c6c1ea10a)
              (.leaf 8675 (packHex 0 [
                0x800000000000029b51cc8315,
                0xd06209e7e2e886c074a0451cc381000a0b26edec38b3a978])))
            (.node
              (.leaf 8676 (packHex 0 [
                0x10000000000000008c0e83,
                0xdc928fa732b6e9502e000ea923010005e233ec228b3059ae]))
              (.leaf 8677 0x1000bbcfbb8deee59bdf4)))
          (.node
            (.node
              (.leaf 8678 (packHex 0 [
                0x1000000000000023b86f24,
                0x1c83714b046a28503ea0189003010002722b5b6547a6803c]))
              (.leaf 8679 (packHex 0 [
                0x200000,
                0x2438ed3692a003ea02eb6fda51b026482b28008020,
                0x18574861391b42528c00022e1820003a07187ef2770c258])))
            (.node
              (.leaf 8680 (packHex 0 [
                0x180000000000003a1caf628dd47fe480c4b42c358396,
                0x21a821c2febf5969a559022eabc100e10033e214200306e,
                0x4473005cda868600027f880c000dfc28cb541674d8b80001,
                0xec308004a7012c0881acd571c086000203429efe70ec2dda]))
              (.leaf 8681 0x2117e339e5a4ae262))))
        (.node
          (.node
            (.node
              (.leaf 8682 (packHex 0 [
                0x80000000000001ee81dca656,
                0x21b3699d3b2086606b803c5e43810005165683abcd94191a]))
              (.leaf 8683 (packHex 0 [
                0x4865e72231c9fccb5e6e802d40090,
                0x10502002154ff5925feec08a81020014e171ac9e020f746e])))
            (.node
              (.leaf 8684 0x100031a536e1aa87a9b3a)
              (.leaf 8685 (packHex 0 [
                0x180000000000000ec4ddc2405,
                0xc7d5c9a9834a85e0600031f00383000558b291e670fdf692]))))
          (.node
            (.node
              (.leaf 8686 0x239e7aeb1781d86d2)
              (.leaf 8687 (packHex 0 [
                0x5cc5dd9dad240d62f8ab8038400cf,
                0x40502000b507855a22c772dc41020004f9a029421726e49a])))
            (.node
              (.leaf 8688 (packHex 0 [
                0x600000000000019c4999d04b1ec39,
                0x543dd1fe1b81de8120540e08005321c6b66d352c95380014,
                0xec4040018e318c57bf050ff98083001070a443726b6223e8]))
              (.leaf 8689 0x100029433f8f94e705d42)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8690 (packHex 0 [
                0x60000000000001cf70e63bb6ea337,
                0xb3e0085e1941a900ece98e0801dd7121c1f4ed23bc080012,
                0x5c404000b9cb4ab6950d725100830003118de6910fa9c5ec]))
              (.leaf 8691 0x5928da4712698d766))
            (.node
              (.leaf 8692 (packHex 0 [
                0xc0000000000002d3cfe73f29cd5ec,
                0x5ced7b061c81fa013c5c8e100351d0e236e1e718b0480016,
                0x404060012b8d44dad6839e7a40860008c1c65792fba4dddc]))
              (.leaf 8693 0x2000331aaa214d1b6f626)))
          (.node
            (.node
              (.leaf 8694 (packHex 0 [
                0x1a1fe7,
                0xe12218bc9a91d1601b60063102810002fc01c6b69a47352c]))
              (.leaf 8695 (packHex 0 [
                0x8000000000000e7f5e3dbafc,
                0x9a3a351888468890a2c0786fc3810002e21919644ab7b766])))
            (.node
              (.leaf 8696 0x264318f6c532f1152)
              (.leaf 8697 (packHex 0 [
                0x20,
                0x6e67d27d60638aa2ec000bb6201000d7f39fc8c90cc2894])))))
        (.node
          (.node
            (.node
              (.leaf 8698 0x62a55f3a452fa405e)
              (.leaf 8699 0x76233f04abb958366))
            (.node
              (.leaf 8700 (packHex 0 [
                0x400000,
                0x1219cb1aa76eb3f25349b2271d20631704218088040,
                0x2179e2d662243114700002b2184000310109226bf886bf0]))
              (.leaf 8701 (packHex 0 [
                0x180000000000017ebe2c22994,
                0x46acfe08f80888b0a5607bb94383000548dfcc9e3ae3b8ba]))))
          (.node
            (.node
              (.leaf 8702 (packHex 0 [
                0x800000000000045f727f0db1,
                0xbcb903999f2986506a203b10e38100046fdc6ae7c9382064]))
              (.leaf 8703 (packHex 0 [
                0x8000000000000c086d216aee,
                0xd3f2c064a5b788609ce07132e381000290ff8baa71bc386e])))
            (.node
              (.leaf 8704 (packHex 0 [
                0x26efe5,
                0x11d6e7c823370601680047a4282000224ee89b60173b212]))
              (.leaf 8705 (packHex 0 [
                0x200000,
                0x12ee7cdc193f88a5c4a1d23f0e60fe409f8d87020,
                0xebcdf02c0c6bbf79c00010c1820068cb24ace397c1df5e])))))))

/-- Kernel-checked Algorithm 1 certificate for `8642 ≤ b ≤ 8705`. -/
theorem certChunk_135_ok : ∃ node : CertNode, verifyNode node 8642 8705 = true :=
  ⟨certChunk_135, by decide⟩

private def certChunk_136 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8706 0x46eb19fdd819f524e)
              (.leaf 8707 (packHex 0 [
                0x200000,
                0xf7f9f19bd3d5dc6f1536ea63f1621cf01b154c7020,
                0x31f33daf5098021fbc0001ba18200195afe23aa4f4dd42a])))
            (.node
              (.leaf 8708 (packHex 0 [
                0xa0000000000479cfacc03e6d61b7c6,
                0xd3ef5b633046a04b6bd9010000000000000003e0ddae6ca9,
                0xe7575d8f22c0af0035f00c0c00ac7cc60a4100ed69200013,
                0x48406006f22d84aa8b8dcf0a0105000d966014e74ec3098a]))
              (.leaf 8709 0x10003302679cb1c0f7916)))
          (.node
            (.node
              (.leaf 8710 (packHex 0 [
                0x80000000000000,
                0xad608e913f50c476c4b4a8218418f00d4e48e0c10d94ad89,
                0xa9ceacc90200320006c00a0800204e4af08b3f32f1800001,
                0xb4304001e5dffe03d226f93300840002569d3f1fb06f5582]))
              (.leaf 8711 (packHex 0 [
                0x1c000000000002a48b34de15da41b685c2b8dc4,
                0x9058c0458fa1c300000000000000124abc931c7dd28c4e9e,
                0x718190008707182898f73899f10205c4c7c0071001061142,
                0x76f97f2f6396299b60000fe0610013b9e7f77d8fdb773,
                0x98208000474e763fc9322534c087000f6815e60ed7f57a9a])))
            (.node
              (.leaf 8712 (packHex 0 [
                0x80000000000001,
                0xd48e0dc43145992f7ce37b21b81dd011eb28e0c4c2664352,
                0x420c4e178b00398008708a0800016f6833bb67538d880001,
                0xfc3040002b849b841bee2507c084000b48f6718111ad8dd6]))
              (.leaf 8713 0x1000316e7a8a012f0bf84))))
        (.node
          (.node
            (.node
              (.leaf 8714 0x1001b6f034e322b38d37a)
              (.leaf 8715 (packHex 0 [
                0xa00000000000387b57c7d71373d692,
                0x91981662b83880340658e1000000000000000202c88cc8fe,
                0xc775f9ba0e40928028128c0c01c3246a6b87b8b21b70000f,
                0x6c40600125a3c81847a8968b81050004adc2d8e5a267a7c8])))
            (.node
              (.leaf 8716 0x4ac6e39c852e5d91a)
              (.leaf 8717 (packHex 0 [
                0x200000,
                0x2058404818408d56d95b81770f811b00bea587020,
                0xb5f9b63becca6862c0001241820003aa242cd77ded8ee2]))))
          (.node
            (.node
              (.leaf 8718 (packHex 0 [
                0x20,
                0x1ab63e48c39b65f500003381810003e972cbe15fe5953e]))
              (.leaf 8719 0x293a64dacfe1423e0))
            (.node
              (.leaf 8720 (packHex 0 [
                0x60000000000c3918fe,
                0xe3019bf9029aacc4b2127440b467783080a0000000000000,
                0x542b9ac1e0d75d42d1a012618018b80d1f48e123c70bc103,
                0x302cc30c6a004b800d500a0c001a7a698ac35f2d97d80006,
                0xc0306002ad1917bef99a58578106000a0cbd8a346ede6d76]))
              (.leaf 8721 0x31219df5946b6f638)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8722 (packHex 0 [
                0x111740,
                0xc384401d507845601000028a22810003321f75905835b29a]))
              (.leaf 8723 (packHex 0 [
                0x40000000000000004be2a4f430863a3d36cea053c0192,
                0x9c6020007851135502b6af7e41020004372bda28ff43c9fe])))
            (.node
              (.leaf 8724 0x2389d99724166887e)
              (.leaf 8725 (packHex 0 [
                0x400000000000000c694e209ef8fa06417a3be08240345,
                0x9c6020012686d73020b5fdb24102000b8f5b0069d7c31b50]))))
          (.node
            (.node
              (.leaf 8726 0x22e2d0870e3397cc2)
              (.leaf 8727 (packHex 0 [
                0x10000000000000015b338b,
                0xb85c4055569121f0346012320301000a3c9c68b3d6e388de])))
            (.node
              (.leaf 8728 0x2a18c9cd2c19083fe)
              (.leaf 8729 (packHex 0 [
                0x80000000000000dd159093c8,
                0xc2c3e0a5673986806f403fef0381000355b8410596911622])))))
        (.node
          (.node
            (.node
              (.leaf 8730 (packHex 0 [
                0x20,
                0x1b801286d8d3ff634000068020100021ddc2705a4f07e4c]))
              (.leaf 8731 0x402b1b746137ee114))
            (.node
              (.leaf 8732 (packHex 0 [
                0x40,
                0x59329a2e2aa1ebe716c000ea0203000d9ffcfdf7de4f7c0a]))
              (.leaf 8733 (packHex 0 [
                0x18000000000000c5b6a384ac4,
                0x2ea5d0218508930b3208d30a383000e3757c416ee53eddc]))))
          (.node
            (.node
              (.leaf 8734 0x1c393d5cdd79eefb6e)
              (.leaf 8735 (packHex 0 [
                0xc00000000000000f14425f792e,
                0x1a0104807c124807f110c080029247fd55e334d41d8000c,
                0x1c4040001d0815b5c537e832c08300032feb28b915134e00])))
            (.node
              (.leaf 8736 (packHex 0 [
                0xc0000000000008a6455d1be6db217,
                0x262296e620825a01a6f80e100271f8f89218d73894b8001b,
                0x40800453e2975bbb2c22f740860002bbf9164621459858]))
              (.leaf 8737 0x37278b7fc5aa34f28))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8738 (packHex 0 [
                0xa00000000000468cbfb8022c9be8e6,
                0xbd3357a28c33d82d14b0e100000000000000008634ac9d45,
                0xa609f53bea40888023bb0c0c00e794d3580ab5ecf0a0000e,
                0x28406001b04df5185d42ddfa810500021dada373e092d71e]))
              (.leaf 8739 (packHex 0 [
                0x102bb9,
                0x13833cae06db48600c00019262810012f193bb2f0fbc2024])))
            (.node
              (.leaf 8740 (packHex 0 [
                0x1000000000000000332acf,
                0xf80a0d0d8bfd389022c0093343010004723ee72ff1edc45c]))
              (.leaf 8741 0x2000a6c996a37e84de468)))
          (.node
            (.node
              (.leaf 8742 (packHex 0 [
                0x2000000000002af79ec5bbf9b82a2edc044eec7,
                0x18a4e0c347a20380000000000006b9af40ff258afdd320d0,
                0xff861064c0363543860000000000000004a8cefa5e16baf7,
                0x54be0f01ec00786028501ec076cc3fa9876b5e200085a102,
                0x2c667e8a4d5222febc00009406100055793bcd9b65af41,
                0xd020a004004720af28b67b34408800077c5ddb3fad482c6e]))
              (.leaf 8743 0x4344b327b2d70a250))
            (.node
              (.leaf 8744 (packHex 0 [
                0x1000000000005a84a920b4632,
                0xb26270d7c79f8ec15a41a7876402000610d3fd7fb0b40ef4]))
              (.leaf 8745 (packHex 0 [
                0xa0000000000287a3c2f90524f838e2,
                0xd36c02637c50285d2dd10100000000000000108454c287a0,
                0x39dd56ad1d40c1803fde8c0c00e1c773813e2e4269a80015,
                0xe0404002ce4a5e0ea0df0cc0810500085c44bd28636e14cc])))))
        (.node
          (.node
            (.node
              (.leaf 8746 0x2b2be73ffb8a3d5f6)
              (.leaf 8747 0x3d0711bf8832dcab4))
            (.node
              (.leaf 8748 0x100136e754ada532f5898)
              (.leaf 8749 (packHex 0 [
                0x20,
                0x5e47c3cecde0dd8800c0012c02010002d6b23eb02bdc6c22]))))
          (.node
            (.node
              (.leaf 8750 (packHex 0 [
                0x12a248,
                0x70f36f9c77f4844016a0047ec28100020a99e0be39a29ef2]))
              (.leaf 8751 0x5e40b4e7392ea7ae0))
            (.node
              (.leaf 8752 0x12a696ccf47801b88e)
              (.leaf 8753 0x20b9fb1e94cb269e36)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8754 0x96057412b30cfed26)
              (.leaf 8755 (packHex 0 [
                0x4000000000000000d1e61edd10ba6024c373e05f801f4,
                0xd0602003591df838172f2417810200022239801b4c692a84])))
            (.node
              (.leaf 8756 (packHex 0 [
                0x80000000000001efecee9011,
                0x9b3c0226014f86606b603c320381000271505f01154ac2a6]))
              (.leaf 8757 (packHex 0 [
                0x600000000000026c90b37478029a3,
                0x77713b361f423c8184910e08063d49f8464eaff950680019,
                0x844040039686addb6dbb5140c083000be17034e176dd4ef0]))))
          (.node
            (.node
              (.leaf 8758 0x24d3779bd9dcbed3c)
              (.leaf 8759 0x1165741e55d8d34322))
            (.node
              (.leaf 8760 (packHex 0 [
                0x80000000000002,
                0x7e01fb713ebfd7150116721a41c20104700e0ce667f0f19,
                0xc76332319200370007d98a08000365cc5cd0539284f80001,
                0xe4304000b8c1d7a0f9ae0a394084000358e4741eb0f3ecd8]))
              (.leaf 8761 (packHex 0 [
                0x180000000000000ab5f225963d5,
                0x5bb1a32078417280bc6f0c1000cabdd7da27de95cde8000f,
                0xc04080030a8a164454cdfc6f4087000257ca8214ac761efc])))))
        (.node
          (.node
            (.node
              (.leaf 8762 (packHex 0 [
                0x80000000000001,
                0x2b1bda190da6c054020829e1941a600ea1a0e0c3276af6ec,
                0xeb7c41f696803480073f0a08009607ca332dd62c88300001,
                0xc830400046fea2dc4e98053ec0840005317c01c9715d0562]))
              (.leaf 8763 (packHex 0 [
                0x40000000000000030c6dfd1023733da5ffffe05000174,
                0x5060200029a678425fd4df69c10200038c7d0ebae299d066])))
            (.node
              (.leaf 8764 0x1000a307bc4bcc582d6d0)
              (.leaf 8765 0x2000f93be3a46323c74b2)))
          (.node
            (.node
              (.leaf 8766 0x1a6cbf8d0cee515040)
              (.leaf 8767 (packHex 0 [
                0x8000000000001e114c43eda3,
                0xff2a6dc3ef9989c0c340a310038100031e8eb0fc4e32acd8])))
            (.node
              (.leaf 8768 (packHex 0 [
                0x3000000000016ac44baafe2a2766d6683,
                0xd5d1238382c51c324804495048833c1cac9933880224005b,
                0x502000d8bcdf08c6a3667e810300047271995de711866a]))
              (.leaf 8769 (packHex 0 [
                0x6000000000000580445cf2933c68c,
                0x86f1307622c29401ecd10e080329f0a0bdebef13e478001d,
                0xe44020016c4d8b4a6ec84154c0830003aa21f9e3c58a1564])))))))

/-- Kernel-checked Algorithm 1 certificate for `8706 ≤ b ≤ 8769`. -/
theorem certChunk_136_ok : ∃ node : CertNode, verifyNode node 8706 8769 = true :=
  ⟨certChunk_136, by decide⟩

end Papers.arxiv_2406_06191
