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
# Algorithm 1 Kernel-Checked Certificate Part 13 (`2434 ≤ b ≤ 2689`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`2434 ≤ b ≤ 2689`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_038 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2434 (packHex 0 [
                0x80000000000005,
                0x9f668fb370978c2008cc41e200250019b39100ce9e15abb5,
                0x38c667d5f18045800baa0c08005b4690c71674927cf80002,
                0xa430400019554a7a7edd2e2e808400072fe81ab640afd2bc]))
              (.leaf 2435 (packHex 0 [
                0x200000,
                0x35272b7e20e64fb609b12330a0099c0450147020,
                0x6cbea1a7c2dd4fc540000c4182000361d9a7246355dbea])))
            (.node
              (.leaf 2436 (packHex 0 [
                0x300000000000004b8c2323311cb8e24be,
                0x7a5b0e60ffc0a140c804007336895409ef7d4df400f80018,
                0x30504004654eb3cae9263d3c4103000523dc2310967453a0]))
              (.leaf 2437 0x20003ef0675f0dc6c0376)))
          (.node
            (.node
              (.leaf 2438 (packHex 0 [
                0x300000000000071ed6a353e63db2f2679,
                0xa89b13c18d014f3d08040176186e5d8fc6e0a7fc014c0027,
                0x6c50200479d159b0c56946b2410300026b5afd28b1e62e98]))
              (.leaf 2439 (packHex 0 [
                0x20,
                0x8c7a359dfd0bfc56400068a201000245dec7e8e92c411e])))
            (.node
              (.leaf 2440 (packHex 0 [
                0x400000,
                0x39e7004e5834d36fb2ceb6fc31fa2fdc3e99709040,
                0x12ac003461da9bed340002ea2040007789d36e202bf099e]))
              (.leaf 2441 0x10002f7767fd4b8b5509a))))
        (.node
          (.node
            (.node
              (.leaf 2442 (packHex 0 [
                0xc00000000000055,
                0x9c6494fcf38cda9574e40e1ec22f81765210140000000000,
                0x1a3613a5d151b544c9035408780235c8c100376b0998,
                0xeff9cb93b80208003570a0c002e6933d4bf7cc42fc80002,
                0x84306002b02a29e7b8e13e65c10600029b93633c5b74ceee]))
              (.leaf 2443 (packHex 0 [
                0x80000000000000082dc1b7fd,
                0xea3e9fa7cf0383c032e0115a63810007936a434a9563868a])))
            (.node
              (.leaf 2444 (packHex 0 [
                0x40,
                0x9403c52789f1cca79000067820300175aab8ff1b2e86596]))
              (.leaf 2445 (packHex 0 [
                0x32fe87,
                0x21e90146b95c2760106002a26304000311ebbadca09131a6]))))
          (.node
            (.node
              (.leaf 2446 0x23ffe7cb2a649b1f2)
              (.leaf 2447 (packHex 0 [
                0x800000000000093d5670baf4,
                0xd7411d5e9fe388609d2071808401000586213cf2b92632f0])))
            (.node
              (.leaf 2448 (packHex 0 [
                0xa00000000000021481201bda518010,
                0x3f4e2521c41f28134d3101000000000000000055fbc34655,
                0x1edba70b42c05d0012e98c0c0022303f9c6f44ff36280009,
                0x4440600205781fecefbb6ea6410500023cea136c8887f6aa]))
              (.leaf 2449 0xf0c92c30ca19194a6)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2450 (packHex 0 [
                0x1200000000003e1d48c40df84c0,
                0x49aa5c5139240061788106f92200000000000009e57eb1d5,
                0xd9fa705e954f8743c043b02c467203800000000000000d1e,
                0xb14faf20adc383e5c383802f000f3143862cd9a37b69e42e,
                0x9e225401040029b4305002470d9100e7aec21b8000393102,
                0x813252b2730df0849fba00004e86140355a1daac778ec3a1,
                0x9820a002f2a0fa4a3df09c5ac08900039222ee4a76631e96]))
              (.leaf 2451 (packHex 0 [
                0x5000000000059f26e6,
                0x5e448a1d9275e84f4a71f22ec83c45bc9080000000000000,
                0x23d533efa33c8702476d9461000e08051e10e0c047121c41,
                0x11176f0dd300218003798a08004fffb1904de96f1e380001,
                0x2c3040002be02d9385188257408500024ae76c74c2d187c2])))
            (.node
              (.leaf 2452 0x100061db82d1426aac926)
              (.leaf 2453 (packHex 0 [
                0x600000000027924fed,
                0xedc882eaa426c62b5f727a418469ac3890a0000000000000,
                0x61e1105ff228fce2156aba218819800dd5610108f7ce589e,
                0x1ae366bbe2804f800e7c8c0c001132fd9e0f2511c8680007,
                0x944060026a20afb8f1465c02c1060011069be163ab108a66]))))
          (.node
            (.node
              (.leaf 2454 (packHex 0 [
                0x200000,
                0x47c78ea96f3e940c46766d0a80a3404c3347020,
                0xaf3b2e15c11f1618c0000ce1820003fac6e2fe35da9cee]))
              (.leaf 2455 (packHex 0 [
                0x20,
                0x2709a11f307b4388cc00077620100032ebebde1fb182afa])))
            (.node
              (.leaf 2456 (packHex 0 [
                0x100808,
                0x278ab2e9867736c006a00096c28100069563a8a431758fce]))
              (.leaf 2457 (packHex 0 [
                0x200000,
                0xcb9b953600780dc245b3b25f12616501190408020,
                0x261d64d1e63500325400018a182000ba556fba896eb24c2])))))
        (.node
          (.node
            (.node
              (.leaf 2458 0x100034c185e77dfd7089a)
              (.leaf 2459 (packHex 0 [
                0x30000000000000695b58f18b1c62906fd,
                0x20850f811940bce6080401f4f16d8676ea89a2e40108001a,
                0xe0502002f3ca4bd95d7bf9444103001606f39434e7b9df66])))
            (.node
              (.leaf 2460 (packHex 0 [
                0x10000000000002599873d11fdbf5598,
                0x75a3fe627030802854090180000000000000006fde83662e,
                0x5201b4359f40558010588c1000261b13c9173ce2cae80003,
                0x5030a001eaf21337d3e1c17dc08800026268ed727fce9674]))
              (.leaf 2461 0x10002143750ec5c3e6396)))
          (.node
            (.node
              (.leaf 2462 (packHex 0 [
                0x1005d4,
                0xb5565c4ea4a58bc007e000c98281000809fe83cae3bb453e]))
              (.leaf 2463 (packHex 0 [
                0x30000000000002c48f739f7967355fa47,
                0x840b11e15a810b4288040312b6c424429a5e922401300021,
                0xe05020012705b79bca421f7c41030002ad7287993d84d590])))
            (.node
              (.leaf 2464 (packHex 0 [
                0x80000000000003,
                0x16e4e524e765dce545c31e61f8242018b37900c9f8144d13,
                0x3dd54f9a588044800b510c080071b3e747b0669950f80002,
                0x94304000002007fa923d100ec0840003c7451f876277a8e4]))
              (.leaf 2465 (packHex 0 [
                0x400000,
                0x7637d167c7d29587a8eeeb1114a1a68173be88040,
                0x2273f1023bb6cd79c0001c618400032bfa12a4fcccd3ba])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2466 (packHex 0 [
                0x300000000000486838a4611d347f17189,
                0x3bb204314841bed89045415762080d048861608020c0054,
                0x70602000f0e40e2ad5c6298e4103000664f6c182cfe26902]))
              (.leaf 2467 (packHex 0 [
                0x80000000000005,
                0xb6ad7e07c4cf4b9fd8246ee20425581a1bc100ca7847b473,
                0x54df3032f38046000bcb8c080150de62ca0c33f2ab780002,
                0xa830400077de7b18d214451cc084000214fc8e3568a497ae])))
            (.node
              (.leaf 2468 (packHex 0 [
                0x100000000000000010b0e18d2,
                0xdd8e2aa4492c834029e00c896382002e0812d9695d358498]))
              (.leaf 2469 0x200034d3511ae4c8db15e)))
          (.node
            (.node
              (.leaf 2470 (packHex 0 [
                0x300000000000251742d320cb1a44f4e15,
                0xc2031a224bc28468890414b6e89e24da1af4441001b0003c,
                0xe4502000801ef5afb7b592a24103000d2a51ceaceec7a560]))
              (.leaf 2471 (packHex 0 [
                0x200000,
                0x3b74a51db740b825388b00ff13417f813c9288020,
                0x1774846925845348900001a218200028b9a2ff7479c0ab2])))
            (.node
              (.leaf 2472 (packHex 0 [
                0x80000000000000,
                0x2020d1712c38b10a150797614813e0091f78e0c21190e8b5,
                0xe23fd02280802b80055c0a080013f80aec6cc34162280001,
                0x90304000b5666abff901a11d4084001900a4e4fae69ea51a]))
              (.leaf 2473 0xd61c2c63913a8c3ba))))
        (.node
          (.node
            (.node
              (.leaf 2474 0x10009788c4cf1d2612e2a)
              (.leaf 2475 (packHex 0 [
                0x1,
                0x54853fbab3148131090897565242c67508e3b,
                0x7921c00000000000068ddbe9dffca54edec81092c3883e60,
                0x26ac22030000000000000009dfd14b5c31a4ef8fe5c8812d,
                0x541e1828395afd58ac54445d018005b000b6f1420003c0,
                0x5c4b1ae9db64500000c6881000dafd078c3493fd9e000000,
                0xd830800298fbee30aea9c95cc08800087fb1787eb585dfb2])))
            (.node
              (.leaf 2476 0x100035d68b1374d2e8bbe)
              (.leaf 2477 (packHex 0 [
                0x300000000000000921062b3d5,
                0x81ba0bdfec43849043801bc8a38700033dd53a684a941d86]))))
          (.node
            (.node
              (.leaf 2478 (packHex 0 [
                0x8000000000000d,
                0xa22e69143281be4e30aec6e2542dd024b11100c84a6ca995,
                0x34ad52c80a8051800f390c0800525ecff9a325de86280003,
                0x28304000f45723313d6cfb974084000603d644f72596c02a]))
              (.leaf 2479 0xbf8682439bdf6209a))
            (.node
              (.leaf 2480 (packHex 0 [
                0xe000000000000d009593ef68c556188f52dde2382ab0209,
                0xc8101800000000000000eaa5de57874bbe442fd71c1d018a,
                0x83a81c28a502b1f13cfc46b246b007100109c1420013fd,
                0xc0c2b8ac602ee500010c08100047c6d28ed28607c6f80001,
                0xc3080014d6eb5f3d15d596300870003405afef95bc031da]))
              (.leaf 2481 0x2da3f23bd49965b14)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2482 (packHex 0 [
                0x8000000000000000371e20907ad96b81ce66603cc00eb,
                0x806060010ee674d48b5a6759c105000234629f12bb6c6142]))
              (.leaf 2483 (packHex 0 [
                0x80000000000000,
                0x38108a7f7a2296ff852475218819700dc58900c0760faf69,
                0xb2305349d3803480074c8a0800161a38ed211bd237a80001,
                0xec3040008f386397d5cb762ec0840003f1fe7604cb3d075a])))
            (.node
              (.leaf 2484 (packHex 0 [
                0x50000000000366a2bd,
                0x3f7a55373acaf8911f923437945055f09080000000000000,
                0x1428b2d6b64bbfd9148eb3211c1020066fe8e0c03568c876,
                0xbda548ce0580250004200a08004704f3ad57630429080001,
                0x50304000bd695cd0f2de32f7c08500033962f36f2a9792d2]))
              (.leaf 2485 (packHex 0 [
                0x300000000000000014e7de,
                0xc045f65f965595f0188005210304000470581892546de250]))))
          (.node
            (.node
              (.leaf 2486 (packHex 0 [
                0x30000000000398989c1aa2abb88ef5f65,
                0xd6db24439d455d0f09044809324e664e79d6feb402480064,
                0xcc602003e5586ac8b2599d37c103000b2be7376a5731f534]))
              (.leaf 2487 (packHex 0 [
                0x10c227,
                0xc310a9a7d844e1400ec0023aa2810003daaf385b50f24fa6])))
            (.node
              (.leaf 2488 (packHex 0 [
                0x20,
                0x146ec419e9d5129c5400033420100023b0e25bbf290c3e8]))
              (.leaf 2489 0x348f786352931330c))))
        (.node
          (.node
            (.node
              (.leaf 2490 (packHex 0 [
                0x7000000000041c62c51,
                0x570814f41ae367603723a387c52819c90c0000000000001b,
                0x33adb498181652af49d6a61a81c601083210140000000000,
                0x155c9c6052866aac471a84072001a6f8c10012e570be,
                0x18bcc17c22801c8002a50a0c0007cf5a9bf1d1b1ed900002,
                0x1c308002a7a5d7bf4b16de778107000314adb2bd618abbb0]))
              (.leaf 2491 (packHex 0 [
                0x80000000000003aef04c2831,
                0x2e8658caa47a87007a404abbc4010005b48399454f230fe2])))
            (.node
              (.leaf 2492 (packHex 0 [
                0x6000000000000170dfa3b74fea0ff8fa3,
                0x95d1100128c0ce8a880811b876ad25c385d4721c0110001c,
                0x8050600025b03138a36c486c81060004e03d4599b8b88abe]))
              (.leaf 2493 (packHex 0 [
                0x180000000000b4375d9663e2a,
                0xc64c2d32597f8f216861c4b004830007f02d1e05e92ffc56]))))
          (.node
            (.node
              (.leaf 2494 (packHex 0 [
                0x8000000000013567a9a6e519,
                0xa026e5ef270f8e414a6187b88481000788d03c3473cf4c00]))
              (.leaf 2495 (packHex 0 [
                0x60000000000068b8e8,
                0x52bd2e7b49162eeebef18020a421146890a0000000000000,
                0x60188a05d49b7d060042fe1040e400540b8e10338f8fec5,
                0xc2df7c465d00318006ac0a0c000ddb4067d97ad048880004,
                0x3c40600045de93a89606b3a981060002a06c8a1b081903ee])))
            (.node
              (.leaf 2496 (packHex 0 [
                0xc000000000034f8895,
                0x61b4fa6bf0a22909d271d22aac33b4509140000000000000,
                0x44df870233bec4be9c47c1a13011d8079f08e203d631e174,
                0xa2d8e49afc803b8008fc8a1c004ee81e885025542b880005,
                0x4c40e0092ac25af404303e58410c000bb3765fa7ada19c5e]))
              (.leaf 2497 0x20faf2eeaab3b352e))))))

/-- Kernel-checked Algorithm 1 certificate for `2434 ≤ b ≤ 2497`. -/
theorem certChunk_038_ok : ∃ node : CertNode, verifyNode node 2434 2497 = true :=
  ⟨certChunk_038, by decide⟩

private def certChunk_039 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2498 (packHex 0 [
                0x140000,
                0x1c07a0dd73f2acf8616867b43e84760306af2020,
                0x2119021b32f881e78ae1e80d0002d4f181,
                0x800dc80bd4811ee56112000153080c0048c90859dcefbdad,
                0x8206000bcf9d945c70d5a20c085000245af0d9985e4dd6c]))
              (.leaf 2499 (packHex 0 [
                0x140000000000,
                0x1961eb867b0fad3314050d613633447704ce101224000000,
                0x55c9fa07f3526f4f2b36a78435038e021209204000,
                0x227b31fcb45dbfa915424583702d400e46438,
                0x776d2383e076af950244801200031343060085185a7a5b76,
                0x371b8a0072000a9a285001ae0de3bb16e1114ba000124103,
                0x283dac5995013918d000001f06180039bcc3b043c9c2f8,
                0xb020c00e8b6f330ab80cdd6e008a00043fc8678d453a1796])))
            (.node
              (.leaf 2500 0)
              (.leaf 2501 (packHex 0 [
                0xa00000000001fc8e61,
                0x94c8d2244927a0bd15319a23b82675c09100000000000000,
                0x794e7efeed10649db4e5720dc0b500391f0e18005c80d66,
                0x2222b175e2801c8002a68a14001be93dc0aa9f9487400000,
                0xfc30c0014f3c92943f33a69c008a0010ee4782e09072aec4]))))
          (.node
            (.node
              (.leaf 2502 (packHex 0 [
                0xa00000000000012043cd80bb75efca,
                0x815b9ee1f423b8183c110100000000000000006fbadde2f8,
                0x830e014314c0680016ac0c0c0062d58cdb7dfe07b810000a,
                0x984060002608e06477f3d5bfc1050002fadf411a9c9e018c]))
              (.leaf 2503 0x234a07c99e2a72fca))
            (.node
              (.leaf 2504 (packHex 0 [
                0xc00000000000e4d0f0,
                0xfee4c6d0dc5a37d792d1d22abc33d7a89140000000000000,
                0x12acef94c7cf53ebb5b21ee13011d807a330e203fc38ad6d,
                0xadb046f80c003b8009000a1c0040887d9b9813ca7a500005,
                0x4c40e0062f9a347e57dd3b7bc10c00023793fcb04a4be056]))
              (.leaf 2505 (packHex 0 [
                0x600000000000a37d97,
                0x3cee3db7f2e395e05e718220b42130b090a0000000000000,
                0xd000964f4948b6978e761e1040e48054450e102de0b331d,
                0x47e02be4080320006af8a0c00341ca9ea4c6689c3380004,
                0x3c406000fa1f466e6eefe73901060009589a30b00cbf6bf2])))))
        (.node
          (.node
            (.node
              (.leaf 2506 0x75f8c26db1e58da42)
              (.leaf 2507 (packHex 0 [
                0x4ac79d83c2252d9f82eb4027c0074,
                0x6c602000c792db134eebbd7481020004441b3cc4791d3f26])))
            (.node
              (.leaf 2508 (packHex 0 [
                0x60000000000000e9b72f0692d70d7dd8a,
                0xa4eb102129c0cfa548080315907207be68be48fc0110001c,
                0x9850600195b565411cf0b01a41060002755e1bcd47919444]))
              (.leaf 2509 0x30005d8c6799689159788)))
          (.node
            (.node
              (.leaf 2510 (packHex 0 [
                0x700000000004693e901,
                0x4a4c652ddc5c0ffddf23c38c0532b4090c00000000000064,
                0x64795e1fb977c676bddd4e1a81c80109f690140000000000,
                0x111eab2dbd3a0a91f42d2c072801a940c10023b0a96e,
                0xc59c500807801c8002a78a0c0015840e1b15713361c00002,
                0x1c308005c952552a4365c38bc107000279f3fd95a383bcf6]))
              (.leaf 2511 (packHex 0 [
                0x20,
                0x92ae113f9cdb0c99000033820100043601020f559cd5a8])))
            (.node
              (.leaf 2512 (packHex 0 [
                0x125bb9,
                0xeed7b87a876b98a011c0030103010002b29a34f28c323fc6]))
              (.leaf 2513 (packHex 0 [
                0x8000000000000025f4812a94,
                0xd8cf9de7c9de83c03340118f2381003d51b6d472a3e297fe]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2514 (packHex 0 [
                0x1524ee,
                0x6bad1c92564df4c017c004e223010006bdb1cd8cc07f7eae]))
              (.leaf 2515 (packHex 0 [
                0x80000000000069d51d270026,
                0xa437bcf075a189c0c2c0a258040100021044dd4992982dda])))
            (.node
              (.leaf 2516 (packHex 0 [
                0x400000,
                0x2cd045118b0b67c1550ad9908e081c0340c87040,
                0x265c73151a07e180400000aa1840002502013e00ab35b4a]))
              (.leaf 2517 0x20003b850977b65d96ffa)))
          (.node
            (.node
              (.leaf 2518 0x312a495f92b66c456)
              (.leaf 2519 (packHex 0 [
                0x20,
                0x3421b8e3fcbbe593cc00073a201000843e255bb8e1c74be])))
            (.node
              (.leaf 2520 (packHex 0 [
                0xe0000000000003eff1480d6aae9f16b872ede23c2b18212,
                0x3290180000000000000112b87db5e5b1cd56ead7d41d818d,
                0x856c1c28f99506ddb3e6f19e4a600720010c914200173f,
                0x6330604441d2d800010e081000624b260dce902a24800001,
                0x10308000445c3e211a2bf5b0c087000277b8a934b684039e]))
              (.leaf 2521 0x6a0e39ec60af4ab1c))))
        (.node
          (.node
            (.node
              (.leaf 2522 (packHex 0 [
                0x80000000000000003d0f21e26dedf5211dac602c8008b,
                0xc46060002828df99510c782481050003d15763b75cfdf37e]))
              (.leaf 2523 (packHex 0 [
                0x200000,
                0xf2d8fc0035e504f8681c670a009a40455e07020,
                0x2865dc0bbda9678640000c418200abdc5753d04ecc7902])))
            (.node
              (.leaf 2524 0x1931ccf7509537bdb6)
              (.leaf 2525 (packHex 0 [
                0x1,
                0x119e6e0687c8b75b0b4c580b1b243868c89197,
                0x1121c00000000000046761363e5d566dc5317b38c3903f20,
                0x277422030000000000000004040cdfe6cc409072de618130,
                0x55881828ae69723ec547e4fae75005b000b961420002c2,
                0x9b1776ff2791670000c88810006e28d63de0bf4451b00000,
                0xd8308000b97239239758c5e000880002050e5742aed020e6]))))
          (.node
            (.node
              (.leaf 2526 (packHex 0 [
                0x200000,
                0x8d3a9b36f8ef05f5443b0719f1d42aec343b749020,
                0x171f60fedb08a7e6f80002a82020002afdd95eb637b727a]))
              (.leaf 2527 (packHex 0 [
                0x20,
                0x1f364f065978cf972c00044820100025a985fcee62b1d4a])))
            (.node
              (.leaf 2528 (packHex 0 [
                0x50000000000354ae32,
                0xbbf926c8522861f605323237404f8d609080000000000000,
                0x1d7f67203bc1efc3156e24e1181008066210e0c05efc223f,
                0x10bf2d92a380250004188a08000257b199f3219261880001,
                0x5030600ecbd801479e1cf86400850002a5e5ea73d5cce9c2]))
              (.leaf 2529 0xcffec54857da85f0a))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2530 (packHex 0 [
                0x30000000000014a29f09bd222a6abd67c,
                0xc6713c18b814d2cc80408137573b310cfbf09d8014c0027,
                0x2c502007d34dfc65709727d5410300039abfd33b1767e736]))
              (.leaf 2531 0x41723186c50112252))
            (.node
              (.leaf 2532 (packHex 0 [
                0x200000,
                0x58148f645a937cb0306a9cb0cc0d8007998c8020,
                0x88cb3b60f74ceb6540001021820006583147692b0e4ec2]))
              (.leaf 2533 (packHex 0 [
                0x9000000000008aff662c2c11f82ca8f5f,
                0x4e151681dd01c745880c15de7e202d208189a3fc01780030,
                0x3c50a00170a033a4f9e7863a8109000278236c773ff009ce]))))
          (.node
            (.node
              (.leaf 2534 (packHex 0 [
                0x10602d,
                0x191aed919df515c00d2001d522810002ada3960f4275bb28]))
              (.leaf 2535 (packHex 0 [
                0x30000000000003dc0277226e9030977d0,
                0x660711614b40f7ec0804040e74228a1888525b0401240020,
                0x28502003d8b9a78321d3ef5901030002c5ec921005face62])))
            (.node
              (.leaf 2536 0x1000657be44490deb86ce)
              (.leaf 2537 (packHex 0 [
                0x200000,
                0x62ef63686527900b4ad5f66a71da2ba035a9f09020,
                0xc9129c9304dadfeb40002b22020003003c838b59d5cb2e])))))
        (.node
          (.node
            (.node
              (.leaf 2538 (packHex 0 [
                0x20,
                0xb201fa91e6637663c0004f82010002f3b044346e3a30ba]))
              (.leaf 2539 0x482a3545b1beedac0))
            (.node
              (.leaf 2540 (packHex 0 [
                0x100000000000001,
                0xc43b986cdca8433ffa14d06278319829dcc101b70ade093e,
                0x32417e343280568010c98c140175cd59dc3c64cb1ec00003,
                0x5c30a00c20ef393124d5f2a84088000c0819f2c536095f3a]))
              (.leaf 2541 (packHex 0 [
                0x500000000000cdaeb2,
                0x16bd5c01c1edebd3b9f1d62b2434abc89080000000000000,
                0x237802ee32c128049bd3fe0f40d280496b8e0c073106185,
                0xf93a0ae3a880200003328a0800afb71b6c4570b55b100001,
                0x1c30600182b2e3a44e86beccc085005c524ffc48a2b97dce]))))
          (.node
            (.node
              (.leaf 2542 (packHex 0 [
                0x200000,
                0x8b4c377cde26186a24d6ed09c0958041d947020,
                0x33a57dc0a4d37c172c0000be18200034bf2faf9efa8967e]))
              (.leaf 2543 (packHex 0 [
                0x60000000000000044f038cb169a25,
                0x230e073e0e80c50041df8e0800153bc5b46ee8e86fc00008,
                0x5c404000ffbebf7cfd6e86e50083000288c347dbbbd6ae8a])))
            (.node
              (.leaf 2544 (packHex 0 [
                0x300000000001019794fb4890c48f00358,
                0xabc71ea2dac39ea88904152d903bfb32a5c5360401f0004d,
                0x74502000347e9c01416c24f6c103007d1734d41c89f2346e]))
              (.leaf 2545 (packHex 0 [
                0x1000000000000018eecea24b7,
                0xfe383f525e1185e06040323b23820005fcb5c40a1214cc4e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2546 (packHex 0 [
                0x20,
                0x292f4922317a536b6c00074c2010002c8b7b0195ed2dfe2]))
              (.leaf 2547 (packHex 0 [
                0x200000,
                0x16abac9d06cc8e87cd8011092087c0381587020,
                0x2cdef0b3390263ad80000b01820002b535f0f7805458a4])))
            (.node
              (.leaf 2548 (packHex 0 [
                0x1005d3,
                0x903ab4859ab26e6008c000ef628100260ade45f22c6dfa06]))
              (.leaf 2549 0x200022a6315f7dc22d13e)))
          (.node
            (.node
              (.leaf 2550 (packHex 0 [
                0x12000000000026df08dde00b6e3,
                0x3b80238d15a41864a0881891220000000000000790d3b164,
                0x50f5ef65bfec9543d845902e63f203800000000000002de5,
                0xd77f29b23e6373a247839030200fd00386545f360c3a75c2,
                0x95ca2010a002b1e305004b928aac9c82e795be0003ac102,
                0x8015b9fb863432370a7200005006140013bc487e38e97464,
                0xf820a00c58b98d57eeba04d9c0890008af9f2aeeba24cbf4]))
              (.leaf 2551 0x3329407c254e8110e))
            (.node
              (.leaf 2552 (packHex 0 [
                0x80000000000026,
                0x1b2b6d3b2fe93b60172d3562e83e583d493100ef662b18df,
                0x16eb902eae00670016570c0800114c7a5525c48918c80004,
                0x10404001900ac0975cae7ed6c0840002694cb54ffe2564b2]))
              (.leaf 2553 (packHex 0 [
                0x200000,
                0x96874ce376f8d4017eb5bd0a409f80497007020,
                0x59d795f520153a99f40000c818200032c12bbe1cb4518fe])))))
        (.node
          (.node
            (.node
              (.leaf 2554 (packHex 0 [
                0x40,
                0x7163dcf06bdb5f6ec0004da2030003cf6923852644b248]))
              (.leaf 2555 (packHex 0 [
                0x5000000000007c26f4,
                0x5b06bda4dfac6ce63371ce2a2832ae189080000000000000,
                0x2a963743d39ce7e185141e0f00ce80472d8e0c02ccbd37d,
                0xc1538a3925801f80031f8a0800b236281ff5f726d5980001,
                0x18304001767ace2a7d19b08700850002412e9902975c736e])))
            (.node
              (.leaf 2556 (packHex 0 [
                0x4000000000000000d82511f4c149d1974a0e604380118,
                0xc060200074e5b514ba1e0da3c1020002f15a8b12d34bb95a]))
              (.leaf 2557 0x50007b8cfb16c7285b958)))
          (.node
            (.node
              (.leaf 2558 (packHex 0 [
                0x100782,
                0x75ca05b45b083940090000fa62810002354089e86e5d3f52]))
              (.leaf 2559 (packHex 0 [
                0x1a4273,
                0xfc71cf673602ab2019400568e30100021b212c4eeddd5ea2])))
            (.node
              (.leaf 2560 (packHex 0 [
                0x200e62,
                0x77c34c2730dcf9e00980011342830002a90b722ba527ffa8]))
              (.leaf 2561 (packHex 0 [
                0x10000000000003d576076fa29,
                0x3ea963b171e989e0c640a745a402000521026ef8c87da798])))))))

/-- Kernel-checked Algorithm 1 certificate for `2498 ≤ b ≤ 2561`. -/
theorem certChunk_039_ok : ∃ node : CertNode, verifyNode node 2498 2561 = true :=
  ⟨certChunk_039, by decide⟩

private def certChunk_040 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2562 (packHex 0 [
                0x800000000000bb5894a7b9eacecd70,
                0xd85243e39c548065b43120c000000000000002262054cbd6,
                0xf1721b13b2c0818020a88c08000a47479d73fee7e4980005,
                0x3c40400046258909181456df80840005537fbb47d982fc46]))
              (.leaf 2563 (packHex 0 [
                0x800000000000000c53fdb590,
                0x7dcccaf3cf2d839030400fdea3810003014d4c8529e5c8e6])))
            (.node
              (.leaf 2564 0x10002d1b233ddcfa2038a)
              (.leaf 2565 (packHex 0 [
                0xa0000000000002,
                0xef103f5cc5bd4859edb3cc61e822a01704e9013b44f84380,
                0x785a7cea2180658015bd8c0c00187689ecf274288de0000a,
                0x4440600215259578d2ac1433c10500037410f33c777febea]))))
          (.node
            (.node
              (.leaf 2566 0x4c03e3ee83c9d14d0)
              (.leaf 2567 (packHex 0 [
                0x1000000000000891a9e59da1f6138f46427b4e31042,
                0xe844eab921c0000000000000709cd7d54de0e3fd3c009442,
                0xb02aa0147fb1c300000000000000055ff49212e349c7a901,
                0x980d90030c7182843465202aa926f6c3520045000741142,
                0xf7046cb2fcd9424b300008a0810007daf248070fb4925,
                0x60208001a7a4b58e607092a440880003ad2fa98ec4ee9908])))
            (.node
              (.leaf 2568 (packHex 0 [
                0x500000000007ddb86a,
                0x84bb2cefbcbe20e46ef1c6292830b2809080000000000000,
                0x54ba0330ad50e9777fc2e60ec0ca8044ee0e0c013d4e860,
                0x34f09b21e7801f00030c8a0800372afa67bdfa00f4480001,
                0x14306000294a2be799024cb7c0850004abcc43e1c1c8e3de]))
              (.leaf 2569 0x398e0ac75359adfbe))))
        (.node
          (.node
            (.node
              (.leaf 2570 (packHex 0 [
                0x400000,
                0x7a259cde68638c02a4785750c20c9806c5007040,
                0x1934db10fe88dcd1880000f4184003113a644a84b9f9ff2]))
              (.leaf 2571 (packHex 0 [
                0x800000000000001533bde5f4,
                0x30bf2c312d7f847041601a50e3810008bc785fe937d22c94])))
            (.node
              (.leaf 2572 0x10003e006eed9c529c4c2)
              (.leaf 2573 (packHex 0 [
                0x80000000000003,
                0x23c455ceaf7b28f40c083561e4225816afb900c2c1261c75,
                0xd4f87118f28041800a990c0801f557fea8c69d52c5700002,
                0x78304000c171e77aa3404849c0840003a0248ba765e31806]))))
          (.node
            (.node
              (.leaf 2574 (packHex 0 [
                0x3000000000000093a89eda3ad7cc3703f,
                0xfc690de0f3409435480400f2aece7ee26d45daa400f00016,
                0xcc502001438692eaa1147607c10300025b324c1b05f87c80]))
              (.leaf 2575 (packHex 0 [
                0x800000000000004281d56eee,
                0x55f76245cb2584b046a01e0223810002b5ed572af1640992])))
            (.node
              (.leaf 2576 (packHex 0 [
                0x80000000000000,
                0x5cb4b0f81f1526776064a4e16416600b20b8e0c4cfc46842,
                0x580170e596802f8006360a08003a1472812e7af6a0780001,
                0xb83040046b65f11169d1138d008400029d3af870f175d29e]))
              (.leaf 2577 0x1d1e5719e0d82d982a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2578 (packHex 0 [
                0x800000000000043e6993732c,
                0x6ce2c0dee0b87508260533f24010002e62aab8c8f51792c]))
              (.leaf 2579 (packHex 0 [
                0x80000000000000070c73ed21,
                0x3f100230f3e184103960153743810009f8a0ab62d55ccf22])))
            (.node
              (.leaf 2580 (packHex 0 [
                0x300000000000032680e416ee94fe559a6,
                0x151b12015cc10e05480403864b39cf5860419bd001300022,
                0x4502002cd190b55b1a2954541030004610bfeca61ac0186]))
              (.leaf 2581 (packHex 0 [
                0x40,
                0x407c904fecaf8507540004f220300065e626fa747846252]))))
          (.node
            (.node
              (.leaf 2582 (packHex 0 [
                0x10af56,
                0xa7608dea4088e4a00c6001a5628100037bd3ab202e03e9b4]))
              (.leaf 2583 (packHex 0 [
                0x6000000000000010c6c991fa81543,
                0x8d828b6e1080ea0057780e08004b95ecaa83eaacce80000a,
                0x18404000ddd6fe95a24f4c45c08300069d968725e01d28d4])))
            (.node
              (.leaf 2584 (packHex 0 [
                0xe000000000000c63d21abeed1ea7ab33e572e2b8388033f,
                0xed101800000000000001ec3a94dcaf9afbee95758c2281f5,
                0xc4301c2911da72497339121b2a4008b001722182000b3d,
                0xdcd6c0f6b24f4b00015d081000e47530e7afe20377480001,
                0x4830806c317b1fdaf7520c30c087000224005308cacd85d6]))
              (.leaf 2585 (packHex 0 [
                0x200000,
                0x24307f44bdee5b16a1621fafb1862148222bf89020,
                0x1c941a288e3e1378000002242020002299d65cd5ee240b8])))))
        (.node
          (.node
            (.node
              (.leaf 2586 (packHex 0 [
                0x17e995,
                0xb43b3574bbd4b420190005562301000a7e2cc44e83a98c26]))
              (.leaf 2587 (packHex 0 [
                0x13fc35,
                0x55e5aa5ef7395ca015c00435a3010002230356fe0b25bd34])))
            (.node
              (.leaf 2588 (packHex 0 [
                0x1000000000000001aecfe91c7,
                0x29111fcae261846040001978e38201bfb6d7180cdb9d15b0]))
              (.leaf 2589 (packHex 0 [
                0x600000,
                0x3e6bc723c5a6db7b6d427170ba0be806297c7080,
                0x3949b519eb6045d71c0000e81870003a89ce42be5201608]))))
          (.node
            (.node
              (.leaf 2590 (packHex 0 [
                0x200000,
                0x7062fe8238d16103ed63d7fb13c18c014dd548020,
                0x33ba1ae913fd0b46dc0001ac1820011caa56ab671d01c4a]))
              (.leaf 2591 0x51408553d8367f19e))
            (.node
              (.leaf 2592 (packHex 0 [
                0x80000000000004,
                0x17b97bc63ad39c384f5b6ce1e021a815ee4100c9811e2411,
                0x7389b1be668040800a540c08001eae0a427a4c4f8b780002,
                0x6c304000638dccb8312b16034084000362d7e3a4f2fc4a34]))
              (.leaf 2593 0x39160af33d592ab8a))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2594 (packHex 0 [
                0x100190,
                0xe9aba14e407597a0076000b54281000323cf3a6795d643b0]))
              (.leaf 2595 (packHex 0 [
                0x6000000000001e9439,
                0x3cdf7f26a87626e0cf91541b6418b21c80a0000000000000,
                0x57df27e433fb356f5fbad60e80c50041cd8e1010bbbb4a1,
                0x587bfa61a2002c00057a8a0c011c89be8108a82cae280003,
                0xa43060015c6c5b12a84ddfcf4106000e36c829aee7fd094c])))
            (.node
              (.leaf 2596 (packHex 0 [
                0x10000000000000002755ee,
                0x296a32be5f81b770216008a023010012cacc9e6030b12bba]))
              (.leaf 2597 (packHex 0 [
                0x1800000000001fdd1c05ec8f5ca01b0,
                0x4992d63c459206f33c9224000000000000000ae9876993c,
                0x542665827c0868022e68c1800156777b5dc62c241180005,
                0x7840e0091b7b1e3e3328d6f8008c00059484ebb708c2b9c6]))))
          (.node
            (.node
              (.leaf 2598 (packHex 0 [
                0xa0000000000000c3213920ffe0d82f,
                0xf496c7e18018a80d1138e100000000000000006f54f3da72,
                0x4662f55ae0404d000dd08c0c0143e2ebb91a25b3d1780007,
                0x4c40600064a3040912a7f5db810500036d14c1418ebb3100]))
              (.leaf 2599 (packHex 0 [
                0x140000,
                0x64e86cd3b4d3bbf90faed80c4004a003361e2020,
                0x1ad2e20abd8906382fec380d5002f74181,
                0x8014633bf3c32e44cc7800015e880c015b0bf42be9919abf,
                0xa8206001982148a166e1bda080850002df988e310fa9b53a])))
            (.node
              (.leaf 2600 (packHex 0 [
                0x140000000000,
                0x46b322d3607bf38c092fb1d7ae34c4a085195d9224000000,
                0x27d369a91bea7adfc52aa4ac3683ab022ec8204000,
                0x1cbbc850c85fa10dc7f52e83802e800ef3238,
                0x7481cda3dc8bb62f5b48001260033323060072dea89dfc95,
                0x300a060074000af4286002d432a95d26a86701e00012c103,
                0x11553c9f706312a45f0000200618007db92872d915e562,
                0xf020c00503f4e441b6af0183c08a0006b8f96abcebd7175a]))
              (.leaf 2601 0))))
        (.node
          (.node
            (.node
              (.leaf 2602 (packHex 0 [
                0xa000000000002cb500,
                0xa45967696e31648efab1a6250428d0489100000000000000,
                0xbc91b148a9300928ac96220e00ba003bd20e180a552f56f,
                0xcddb381ea7801d0002bd0a14001dc52cfbc186d0faf80001,
                0x30a000b49c70a3a5ef38b9408a00023e414e8bc07d25ae]))
              (.leaf 2603 (packHex 0 [
                0xa0000000000009591bea90952583a9,
                0x1bc6d76200250819b7b1010000000000000000c495f19f67,
                0x2a20288798c06b0017be8c0c00a744d209cb44633920000a,
                0xf440600095db6c33aac3f1df0105000422d5d5c0d6d3894a])))
            (.node
              (.leaf 2604 (packHex 0 [
                0x600000000002e36987,
                0xb264fed815b6484106f2683f0863118490a0000000000000,
                0xbc9d9c09f8b0eefb9b36f9e18018b00d1660e1124f35f3b4,
                0xb91971655004d000dd48c0c003f24237429f5e089100007,
                0x4c4060042e93cef161715d5dc1060007de440e37cc5660d6]))
              (.leaf 2605 (packHex 0 [
                0xc00000,
                0x149a1deff5789cab847bc46fa31e22ca437be6c90e0,
                0x69aceba3284c912a800002bc20c0004238d3e68a35f1ce6]))))
          (.node
            (.node
              (.leaf 2606 (packHex 0 [
                0x800000000001c2dbec078857,
                0xb73085d3ad278d813241593804810002f476b791e4d9467a]))
              (.leaf 2607 (packHex 0 [
                0x600000000000bba4bf,
                0x6ff731daa066cec77ff1541b7418ca7880a0000000000000,
                0x1f42548a8585d9d31b437720e80c58042018e100a10347bb,
                0x82ffddda6d802c00057d8a0c0a473bfe8222d98369680003,
                0xa43060010a1c9355ccb8f72d41060009e0c36b1edf20a3b0])))
            (.node
              (.leaf 2608 (packHex 0 [
                0x800000000000000293796501,
                0x83c1a48262e83b031c010ba2381000686e864d1b2d42572]))
              (.leaf 2609 0x1000413f7ed99a57af4a6)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2610 (packHex 0 [
                0x300000000000012039f38dce0c33e95b5,
                0x5c630f010e00b075c80400ea7ba7299b297c720c01000019,
                0x98502000f6ffbe096ca2d9bd010300087580d30a546717f8]))
              (.leaf 2611 0x4570197702e448eb6))
            (.node
              (.leaf 2612 (packHex 0 [
                0x100000000000073532239c382,
                0x53200c4cdce18a40d040b580c4020002b9f10e549822fc2e]))
              (.leaf 2613 (packHex 0 [
                0x600000,
                0x91950fe80b8dbb9590f034f0bc0bf40635a87080,
                0x3b1f55e9a6e304cef80000ea18700026c2b22d89027e178]))))
          (.node
            (.node
              (.leaf 2614 0x3abb5368883e4d926)
              (.leaf 2615 (packHex 0 [
                0x200000,
                0x10862057b1af152bf777ab07005cc01dcb07020,
                0x7750706b84aeca386c00008018200020c85fb639cb65a84])))
            (.node
              (.leaf 2616 (packHex 0 [
                0x449e48de298a16330059002d4008f,
                0xa460200047e712261620ea334102000da2ed0029d2dcf684]))
              (.leaf 2617 0xb32a796b4061a7196))))
        (.node
          (.node
            (.node
              (.leaf 2618 (packHex 0 [
                0xe0000000000041e95ddc6a50da638d8f241762b838f034a,
                0xdf101800000000000001c6488853f4150c290c65542281f8,
                0xc6561c2a38f96d3abeef9adc293008b00175518200114f,
                0x2efe18ea3ff50000015f0810000ceb0d5e8bec1e9b500001,
                0x48308001df7db04f26716760408700040b335d1fc0ca0962]))
              (.leaf 2619 (packHex 0 [
                0x200000,
                0x498c0a2a09927d3669d30b084075c02c3dc7020,
                0xaa9e7f27c83ae579c00009c182000515b64660b678b17e])))
            (.node
              (.leaf 2620 (packHex 0 [
                0x200000,
                0x1124cba04f880791b3394ec90ec10880aa6fc8020,
                0x9056607ecea1f8ae800013218200036c9ceac156e153aa]))
              (.leaf 2621 (packHex 0 [
                0x40,
                0x9ed5c9a819fce70400003d22030003b66f9a0a9487d1a6]))))
          (.node
            (.node
              (.leaf 2622 (packHex 0 [
                0x41b614f01f85bf0257a8c022c005d,
                0x24602000d2e91f1f69e5adeec1020002361f295ee6658ccc]))
              (.leaf 2623 (packHex 0 [
                0x80000000000000050cbf933d,
                0xb18820a6f8ee83602c000d9c0381000360c1c6cff3f5733a])))
            (.node
              (.leaf 2624 (packHex 0 [
                0xa0000000000001,
                0xb128d7471c314a15a9b6a761b01d20113f21013329d6334f,
                0xdd6161b9e0805800113e0c0c007175fe3b099bafed800008,
                0x9c40600e129549d4ddfc3494c10500053ab3e41b7ba19bf6]))
              (.leaf 2625 (packHex 0 [
                0x200000,
                0x662c9a56f36459f8555d381313417e413ac288020,
                0x123dd14cd5e4724ca40001a01820007712cd23596b99d00])))))))

/-- Kernel-checked Algorithm 1 certificate for `2562 ≤ b ≤ 2625`. -/
theorem certChunk_040_ok : ∃ node : CertNode, verifyNode node 2562 2625 = true :=
  ⟨certChunk_040, by decide⟩

private def certChunk_041 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2626 0x10008b8cfc3b24db0dbd4)
              (.leaf 2627 (packHex 0 [
                0x200000,
                0x22ced64b311e2fa511cd0438b1c8293c30dba89020,
                0x4e9ac2d9501bbd2d40002902020003aecef550786f0ffe])))
            (.node
              (.leaf 2628 (packHex 0 [
                0x3000000000004a2d8500c4485831a05e2,
                0x8fef196232c257b3890408f3d00216de3bc9289001a00039,
                0xd8502000f51a3ae0e08e87fac1030003169f9a4a7b7797a6]))
              (.leaf 2629 0x10007d73ca623e691d042)))
          (.node
            (.node
              (.leaf 2630 (packHex 0 [
                0x200000,
                0x14237dc885320b69129b970780680023fe47020,
                0x1fffc540b64273b0a000008c18200027321ec245626843a]))
              (.leaf 2631 (packHex 0 [
                0x20,
                0x196b37eeb40c95b8bc00070c2010003bda70d9ccb7e48b6])))
            (.node
              (.leaf 2632 (packHex 0 [
                0xa0000000000000,
                0x860c1fe45be68a33f01f6ea17818100c8a90e1047fbadd17,
                0x7e2fd54c1e804b800d5c8c0c0336b0734caca6111cf00007,
                0x1c406003df11eaac9ea149d8c1050002bf675fc3aa065282]))
              (.leaf 2633 0x10002badfbddf72b53aa0))))
        (.node
          (.node
            (.node
              (.leaf 2634 (packHex 0 [
                0x80000000000005a4a6476e35,
                0x803ad72e3dce86b0734043c52401000486eea0902d157da6]))
              (.leaf 2635 (packHex 0 [
                0x1000000000000dca39fdf6362d11b3b291559e31844,
                0x20470d2921c0000000000000cf9186643a8a71fc9bb9b0c2,
                0xb82b50150ac1c300000000000000015432655528f229f405,
                0xe080dc0031da18280e36b0f37f0bfcdb01a0046000761142,
                0x802cdbf5130e016a059100008b88100011cd0550f2fb6834,
                0x50208000e701b905135b0e49c0880002ebdeac4223957c12])))
            (.node
              (.leaf 2636 (packHex 0 [
                0x400000,
                0x21c77ae0e31c2fb590110307806740238847040,
                0x29f548c7698566288c00008a18500022f58142a34435c5a]))
              (.leaf 2637 (packHex 0 [
                0x30000000000000001884ac,
                0x7ab9097c26a17019a0058fc3040002495c0c4fcad50e1a]))))
          (.node
            (.node
              (.leaf 2638 (packHex 0 [
                0x200000,
                0x45c0f520c38ac35625bda98311f62f443d52509020,
                0xa176f05cb1c5eb0580002de2020003e257ceb53dc469d8]))
              (.leaf 2639 (packHex 0 [
                0x600000000000001bc36d1d3dad0eb,
                0xc9bbf1a612c1168075230e080047e9ebf76b169110f0000c,
                0x44404001d6c5fcab7b415a064083000343aee88cc840060a])))
            (.node
              (.leaf 2640 (packHex 0 [
                0x6000000000003fd1c6,
                0xb46962966f831aa5e5719a2398263a7490a0000000000000,
                0xf12ab0e49c9cb8ff6c01b61100f5005ea98e101ccaeff85,
                0xc09c8aa05c80348007530a0c0003ebca96234e3193580004,
                0x884060007ead3dde9157dd784106002059b7bbb2b84d3b9c]))
              (.leaf 2641 0x83481358b885547aa)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2642 (packHex 0 [
                0xc0000000000000006cbf9453a85b7,
                0xb226c3ea0f00cb8045640e100017a7126aba472bcef80008,
                0xa440800a329e08fd817239b7c08700048142b143b409fcc6]))
              (.leaf 2643 (packHex 0 [
                0x102f20,
                0x976c5ea821d2a7200d4001d8c281023eebc6f2322470a09e])))
            (.node
              (.leaf 2644 0x10008d47d0c71389dae12)
              (.leaf 2645 (packHex 0 [
                0x800000000000a5ce3038fe4660d2f1,
                0x9380ec634449204ff16120c000000000000000a1546addac,
                0x9728e2fc3ec074001b3a0c0800049326756a275765400004,
                0xa0404000c275ce9fa31428db8084000307da20aeb061077c]))))
          (.node
            (.node
              (.leaf 2646 (packHex 0 [
                0x1004ff,
                0xc6543464e44c190006e000a1428100037d19c34499a0f1ea]))
              (.leaf 2647 0x28aaae4287a4823da))
            (.node
              (.leaf 2648 (packHex 0 [
                0x200000,
                0x4e29a15ce22f704e057b99d112e172812aee08020,
                0x1a2931014f6ac6a49c0001941820008814dadd228a72786]))
              (.leaf 2649 0x2d2861e283cdffd9a))))
        (.node
          (.node
            (.node
              (.leaf 2650 (packHex 0 [
                0x400,
                0xc02c3a8c761b952f9f4a604b40150946020,
                0xaf5907acd491069c800006a182000545762fb5e0cd5508]))
              (.leaf 2651 (packHex 0 [
                0x200000,
                0x3a7d4c2151bc7199f132fa5e31cc29e8322ba09020,
                0x1d69c169cadfc82da00002982020002d74f79b8fe5a1a1e])))
            (.node
              (.leaf 2652 (packHex 0 [
                0x12000000000022486d8eef10b2f,
                0x601a4c64ce243067d88f66e9220000000000000c7242fab8,
                0xd0822a604a6ff6c3e84780308ff2038000000000000018c9,
                0x87aa8a3607d4b0ef0683a031401072038641e92dbdbf38f6,
                0x66cbda010e002c8c305003488cc2560481184600003c5102,
                0x800e5b0d59815d49b93e00005186140191a9591229271329,
                0x2020a0014a53f2089c13ec3dc0890002925ae8f4e544099a]))
              (.leaf 2653 0x20016175442e2f966eec0)))
          (.node
            (.node
              (.leaf 2654 0x5885aace363e0924f2)
              (.leaf 2655 (packHex 0 [
                0x300000000000171052ea9e427f3d5dd61,
                0xf98318220b82136e88041053175a68029c84fae4018c0035,
                0x5450200035b146d5afc037e3c103003d98e71b8dc8cb03d2])))
            (.node
              (.leaf 2656 (packHex 0 [
                0x10000000000002540244ef007,
                0x8dba8f4206d08960b88094642402000710e78ac8e3b73f08]))
              (.leaf 2657 0x1000b4b4d89b571085814))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2658 (packHex 0 [
                0x600000000000000c65794b9608fcf,
                0x9f91a4fa1241108070fb0e08004566e5a92502943440000b,
                0xf84040009d3c431bda0a668280830003bda81c53b4258130]))
              (.leaf 2659 (packHex 0 [
                0x200000,
                0x15ab9e16ec3800bbafaa5718f16a1de81c9b2c8020,
                0x2c6363c77efe078be00001f4202000458082a2638b79916])))
            (.node
              (.leaf 2660 (packHex 0 [
                0x80000000000001,
                0xba93fe66b8a74f99754d6fe18419380d91d0e0c2c9e106dd,
                0xee76dcd47280340007328a0800de1d409729a25e61d00001,
                0xe8304000947ef3c704ed4c6a4084000723727aab072374a2]))
              (.leaf 2661 0x10013bbe02d6bc85f3890)))
          (.node
            (.node
              (.leaf 2662 0x3888b035340664026)
              (.leaf 2663 (packHex 0 [
                0x124862,
                0xcaebb34510f905e00c000191228100022ff25c48a4cdecae])))
            (.node
              (.leaf 2664 (packHex 0 [
                0x40000000000000006fe37a42be0b8a2a667ce0468012e,
                0x7860200101ce45e3aeb1cad3010200027dbc67485d64b63a]))
              (.leaf 2665 (packHex 0 [
                0x2000000000000000255eb1,
                0x3c7e87f5c777907027e00b8c6302000b2db6f64e71fa16d8])))))
        (.node
          (.node
            (.node
              (.leaf 2666 (packHex 0 [
                0x6000000000037c974a,
                0xfcdf46ef0a999e739c322e36e44ea82090a0000000000000,
                0x8f9fbb0a188b00d63ac5bfe16015f80aca90e108248ea35e,
                0x24500bcb528046800bd80c0c05635a657b36de6e72980006,
                0x7c40600109c1ae389b7e46f841060002b9ae8e42c0dbf770]))
              (.leaf 2667 (packHex 0 [
                0x600000000000041adca44e21a2ff7,
                0x81ca511616816c00b6c58e080246bf68520fa3e383380010,
                0x7c404001b9503c24617a8bb2010300043d12879366175b9e])))
            (.node
              (.leaf 2668 (packHex 0 [
                0x200000,
                0x3e407d66642ba0b8a7d78b08807a002ef147020,
                0x112b6ce09dd57d94c0000a0182000b6b9008a3f3610200]))
              (.leaf 2669 (packHex 0 [
                0x9000000000001a2cba1b533eb69b3a995,
                0x21e71741f181e826480c0c896a13edf80339d03c01800032,
                0x6450a0045074ca8d95de7df981090013288241844476a392]))))
          (.node
            (.node
              (.leaf 2670 (packHex 0 [
                0x50000000000de91a7d,
                0xe0deb69ac456eb609ef28c44387103609080000000000000,
                0x2665d03eeed6ac83da504ca13c12f8087008e0c0fd83eacc,
                0xaf992ad6e2802a00050a0a080013f7b9bc4a27c4edb80001,
                0x80304001433d5f4223371f884085002278c330ba4b8cb15e]))
              (.leaf 2671 0x243497ea365d589fe))
            (.node
              (.leaf 2672 (packHex 0 [
                0x8000000000011a,
                0xb89d4f70d6a6a0f8f2294ba36c4e3059664120e860c98e98,
                0xda61b9c7a4807a001d988c080026fb9df16fb29f64200004,
                0xe4404000bcf062c872ee0a5140840004c430dfbc22dc4eee]))
              (.leaf 2673 (packHex 0 [
                0x8000000000014960896baf97179fec,
                0x1d83552324456049380920c00000000000000089fd9ae691,
                0xb91739b987c06f80197a8c08003fbcffd0697a2a46380004,
                0x6c404001493ea829a26b388e80840002f30239cd3cf16696]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2674 (packHex 0 [
                0x100396,
                0x525dc9ddbe6b9b00072000a8e2810006a0ce0bef67d809e6]))
              (.leaf 2675 (packHex 0 [
                0x200000,
                0x5ca4bf11b29f51dbb399387851721ef81e52188020,
                0x3f2eb04983e92a27d00002042020010ac1c2e22570fc00c])))
            (.node
              (.leaf 2676 (packHex 0 [
                0x8000000000000015c19b618b,
                0xed6f6adada183f037601400c381001590846de32a4e5686]))
              (.leaf 2677 0x50002f4847b1c5d008e2e)))
          (.node
            (.node
              (.leaf 2678 (packHex 0 [
                0x1,
                0x89e970e6e9d5d9d432b7c3512e4586d309bee,
                0xf121c00000000000039e7a3ee62bb01deea8069f43a84170,
                0x29d822030000000000000004a74f278abe59e1dd5d238139,
                0x59d41828437a2a73b0c7f0aa18b005e000c0d142001002,
                0xe0220895b91c210000ce881000326e06c07a8a0e40e00000,
                0xdc308001552b7854c07cf486c08800078ed8173a683aaed6]))
              (.leaf 2679 (packHex 0 [
                0x60000000000000017adfda92270af,
                0xdc5c0be0e40be803e250e08000de7521db0f77710c80008,
                0x840400014acf7ab75af10f140830003faa8022df823c4ce])))
            (.node
              (.leaf 2680 (packHex 0 [
                0x300000000003337d131c8d6aac7a05e27,
                0x87cf25e3d685ed728904091b24ab71f34ec85a60025c006b,
                0x4c60200267c3ca2c5edf42a981030016a667c37303565ec2]))
              (.leaf 2681 (packHex 0 [
                0x800000000001ec572e979a86,
                0x5de034c320ba8e414b21891d24810002fb64c807ae98e0d4])))))
        (.node
          (.node
            (.node
              (.leaf 2682 (packHex 0 [
                0x10024c,
                0x333363f076772b4006800092c28100032f5ef5abcb87be3a]))
              (.leaf 2683 0x463a1e22dd8003e52))
            (.node
              (.leaf 2684 (packHex 0 [
                0x400000,
                0xc2d8085a0727c35b598025bd31c028482ef93c9040,
                0x2851da2864eabf41940002822040004b4f2dca3b15b52a2]))
              (.leaf 2685 (packHex 0 [
                0x8000000000003e,
                0x9c7c42c03c0d4224d407f862f03f403ec33100f900d1a05f,
                0x344c6d9a1380680016b18c0800b5fc907b7adc2683500004,
                0x184040013b2654ec81e9d5e5c08400048d737facffb92f0a]))))
          (.node
            (.node
              (.leaf 2686 (packHex 0 [
                0x80000000000000b9650d132d,
                0x8de6468769f485a05aa02d5e8381000a08537ed82a0ef2bc]))
              (.leaf 2687 (packHex 0 [
                0x10926a,
                0xe3cc369e991c44800fc00274c28100027f21f65257cb9208])))
            (.node
              (.leaf 2688 (packHex 0 [
                0xc000000000000029b236270f50940,
                0xd33aa8f612c1190076f88e1001de5243682517946ed0000c,
                0x60408000f074db86eee17403c087000285de62328ff1494e]))
              (.leaf 2689 0x26d081f6bcefde9ce))))))

/-- Kernel-checked Algorithm 1 certificate for `2626 ≤ b ≤ 2689`. -/
theorem certChunk_041_ok : ∃ node : CertNode, verifyNode node 2626 2689 = true :=
  ⟨certChunk_041, by decide⟩

end Papers.arxiv_2406_06191
