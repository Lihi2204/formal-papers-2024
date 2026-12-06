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
# Algorithm 1 Kernel-Checked Certificate Part 11 (`1922 ≤ b ≤ 2177`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`1922 ≤ b ≤ 2177`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_030 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1922 (packHex 0 [
                0x1000e4,
                0xe7ed28642494306005c000772281000587e8bc0dd5c6e758]))
              (.leaf 1923 (packHex 0 [
                0x200000,
                0x256ad769449c6e1b41667763b19222bc24b4289020,
                0x164d2e30d65a6048bc000248202000e48ae04ca6a03e4d2])))
            (.node
              (.leaf 1924 (packHex 0 [
                0x20333c,
                0x3bc9c5079386d260098001128283000af25072dbc55d492c]))
              (.leaf 1925 (packHex 0 [
                0x700000000000867f3d8,
                0xb7247cb43893be1fd7198236825e57090c00000000000003,
                0xd5da3226285318852a26161401318088728e140000000000,
                0x673350c1db6b0428e5a3c052000f5a0c10005be6e13,
                0xa8612e7fcf80160001ba0a1000345f168277d3a2cbf80001,
                0x8c3080003922a7e7937341b0410700051be21cfe7abb8c8e]))))
          (.node
            (.node
              (.leaf 1926 (packHex 0 [
                0x1000e6,
                0xbff3bf7892f749a007c000c5c281000a9515366cf1af542e]))
              (.leaf 1927 (packHex 0 [
                0x11601c,
                0x78fd42a89bf27c01240032363010002c2d9be8b5252d342])))
            (.node
              (.leaf 1928 (packHex 0 [
                0x700000000004c2a42ea,
                0xddef55368830c1fc0f232375c4fcb9c90c00000000000017,
                0x1a877da8e52b21c504d65e1a41c001024e10140000000000,
                0x61a63fc661fe983a99b44071001a210c1006553f504,
                0xd0c96da42b001c8002a48a0c000ac042cbe5b8373c600002,
                0x2030600035840f1838673496c1070007c7c788bcdbd0559c]))
              (.leaf 1929 (packHex 0 [
                0x200000,
                0x17f2dc9cf69a32dcfe790b7092086c0377207020,
                0x13da87fd8603d174f00000b21820003012c47688eab5a8a])))))
        (.node
          (.node
            (.node
              (.leaf 1930 (packHex 0 [
                0x26e867,
                0x4a9d0b05734745e0164004668302000adf02b68069e497b2]))
              (.leaf 1931 (packHex 0 [
                0x20,
                0x3ba00ce6ee1d0d0d000054020100066b8b9d5152e661e4])))
            (.node
              (.leaf 1932 (packHex 0 [
                0xc00000000000f7c9b3,
                0x624584b1c8cc734643117e20342058149140000000000000,
                0x2e48900c15f859ce29d3e861000e28053128e20239f1a669,
                0xc057bff02300318006aa8a1c0017e0f275fa810794480004,
                0x4840e00768f0e32459dfded1410c00034f0246b7ebdef1dc]))
              (.leaf 1933 0x20004ba30d7a81c23fd8a)))
          (.node
            (.node
              (.leaf 1934 (packHex 0 [
                0x140000000000002e81963ba86ceb0cfffc6e34,
                0x35038b020fd8202574b761212be0b69026900ad00219e181,
                0x8000fae94c4f356f0c0a000112080c01f54457dcbaf39130,
                0x30206007e3de193a6cc6a6b2408500034b3848515ad60e32]))
              (.leaf 1935 (packHex 0 [
                0x140000000000,
                0x408de434b5a6b4748185e1a362b838c0346301224000000,
                0x233bfed3bf11d1355392a24c2e02e50178e7204000,
                0x55672369425947b33b5ef830025c00a97a38,
                0x703cdbb22a3d447c3d7e800f600261a3060047854483e58c,
                0x86a19a0064000890286000a0221cabc307bedb60000f6103,
                0x2a1544121a5e93d53100001b86180027be16a28cdea69a,
                0x9820c00109541c91d3a59f36408a00027791d46605c8794c])))
            (.node
              (.leaf 1936 0)
              (.leaf 1937 (packHex 0 [
                0xa000000000001af57e,
                0x55349f088a8e9a209b915c1c601a36209100000000000000,
                0x2b24a119af169b2dee680e0c0097802a640e1803d5def6d,
                0xadbfe4a89480190002240a18006c460a91973ffc71a80000,
                0xdc30c000b9d12ea3a89ecdfb408a00041e87f4d7cceebdf2]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1938 (packHex 0 [
                0xa0000000000001,
                0x4fe0924b1e0e89e476f08ae1a81c60108491011d0765e188,
                0x5401625fba80570010d38c0c005c1f795a6f822bf5400008,
                0x9040600252abac2780e3b609410500021c9611ce244fcc12]))
              (.leaf 1939 (packHex 0 [
                0x8000000000001a261303ba88,
                0xd4f7d392b98789d0c3e0a3fca4010002555694332975095e])))
            (.node
              (.leaf 1940 (packHex 0 [
                0xc000000000003a20b3,
                0xae6ae6bb64482d5c8fb17e20442074a49140000000000000,
                0x78993c716a325deca213321000e300534d0e20f653f8e4f,
                0xb58732ef1580320006ae0a1c000d32f5143e1f84a4f00004,
                0x4840e00163bbb7948e1035ec410d0024e493d1f7dd7fb57a]))
              (.leaf 1941 0x2001778c265d23c3dc13a)))
          (.node
            (.node
              (.leaf 1942 (packHex 0 [
                0x800000000000275d8a2df5b9,
                0x734efc69b62a89e0c5a0a67604010004c39ae26581fafece]))
              (.leaf 1943 (packHex 0 [
                0x400000000004869a753cd992915606d6e,
                0x555923237584fc4b890600000000000000173b9e372ce8bf,
                0x397caa360c809f802e4e0e0800146cada06b62fbfc180006,
                0xb84040003534f3f2e90c6ef040840005a9f2a261cd10297e])))
            (.node
              (.leaf 1944 (packHex 0 [
                0x7000000000019100dda,
                0x352bf3f697a221359323437a450752490c00000000000007,
                0x32d4ff62a4d496743c83a1a41c181041710140000000000,
                0x13e0c329ca810b892e7654071801a460c1001dc9b8ef,
                0x2bc4fea601801c8002a70a0c000a1e9f59d8b233cdc80002,
                0x243080029cddb219d72ac19041070003003610f192209f02]))
              (.leaf 1945 (packHex 0 [
                0x100e73,
                0x196fc452419e34a00a400133a2810006e1f5c618cfc357bc])))))
        (.node
          (.node
            (.node
              (.leaf 1946 (packHex 0 [
                0x200000,
                0xc2d86e48cf3d2f402d11790900844035bd87020,
                0x24b476459151c0eae40000b0182000219feb4be0940c75c]))
              (.leaf 1947 (packHex 0 [
                0xe00000000000c1e497a10d69ab2d5c0444f0e33447504ca,
                0x8992180000000000000673f683ce965ae5083bf0fc280266,
                0x1137e1c2d3e5f65ec8cea50ca95500a5001ef0182003de9,
                0x69754d91687a5d0001bc8810005f1d375984d6096d900001,
                0x8c308001ed728ae2188d1bee41070002059f4a5675e9d594])))
            (.node
              (.leaf 1948 0x1000296d0748a3a213db2)
              (.leaf 1949 (packHex 0 [
                0x400000,
                0x49360d8759d991cf3499bafadb230370c4f0d389040,
                0x158c96b491cd1dd9dc000358204000337edc686857124aa]))))
          (.node
            (.node
              (.leaf 1950 (packHex 0 [
                0x300000000000013d6424f3374ba4456ad,
                0x8d210e810300a47cc80400e1519e8d07154bf38c00fc0018,
                0xd45020014cf9001f206b0e0ac10300091441efdbf113fd9a]))
              (.leaf 1951 0x77aabdd4a6adbc1e6))
            (.node
              (.leaf 1952 (packHex 0 [
                0xc0000000000000047a97d476792f7,
                0x9250aade0e80c400413f0e10009945fa6c53c5a571180008,
                0x704080017dce3d84c1e9498080870003619d46b69447b0f0]))
              (.leaf 1953 (packHex 0 [
                0x3000000000016a89e4f4cf532a736c6ef,
                0xbb7f2083190425cb090437f4027fddb0d6045d8c02140056,
                0x106020000bbda0463c1e324e4103000a1b95bb80aa011dca])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1954 (packHex 0 [
                0x435a150114a82648173e802400062,
                0x48602000be470f81adb8f95f81020002cca33e9043131410]))
              (.leaf 1955 (packHex 0 [
                0x140000000000,
                0x1ad5b290bc67e8868898ef2bc46854303fabf2020000000,
                0x92ef9d0709d3ba5eebc380ee0038df181801cc2,
                0x90135d04ea9beb000196080c003f10c5632203774c880000,
                0xb4306000d2c1e7c423ae02ae408500022632f442faa0437e])))
            (.node
              (.leaf 1956 (packHex 0 [
                0x200000,
                0x4f8e092931ac4a97014a05d631d62b4434eb009020,
                0xe6f183f1ed274950c0002bc20200025c18d4eac4e1379e]))
              (.leaf 1957 (packHex 0 [
                0x600000,
                0x2606a08814fc4efd54386970ca0d5407726c8060,
                0x3447ea437364397a40001061870002875e8fc68e414bc2]))))
          (.node
            (.node
              (.leaf 1958 (packHex 0 [
                0x1,
                0x2026096e5ee3caaa061711a20a3b857b06c36,
                0x6121c00000000000043287934decff4ea1bb4b7f43383630,
                0x1e98220300000000000000056f5c717eb7fcafb2d56d810c,
                0x4532182821df074e58ef4b8e07300520009c8142000f2a,
                0xb8ff5a693838590000b088100023ff7bf71cdd455f880000,
                0xc830800651e971dcfc60c66ec08800023dc25551a6d6962e]))
              (.leaf 1959 (packHex 0 [
                0x1172db,
                0xdfc77c9314e127800d4001db0281000984ca7467390da8c0])))
            (.node
              (.leaf 1960 (packHex 0 [
                0x30000000000005ac6c4ace29593a20d1e,
                0x47bb128169c11f018804096b3cadfba35b0863a401380023,
                0xf8502000a750ff5b7ef0e78b410300072516c0d5ce457680]))
              (.leaf 1961 (packHex 0 [
                0x200000,
                0x3049beaaad2bc8fe8650928071ac25d42a4eb09020,
                0x6eb986b21cd542d94000270202000f648c6a7fe5df028c])))))
        (.node
          (.node
            (.node
              (.leaf 1962 (packHex 0 [
                0x20,
                0x10619d98f166ab87dc00046620100022a4275c757268a62]))
              (.leaf 1963 (packHex 0 [
                0x11baaf,
                0xcef3e42a764c46a010000285c301000a405f7b98c78f8fba])))
            (.node
              (.leaf 1964 0x10002558c8ec1e88d8ed6)
              (.leaf 1965 (packHex 0 [
                0x9000000000000d792b2a279c67b5c9d34,
                0x85e7138185414488080c08c0724683573998574801480027,
                0x850c01fee3aaa861a2ff65dc10a00067a959aeb84565db4]))))
          (.node
            (.node
              (.leaf 1966 0x24feb0bc6ecdf42d4)
              (.leaf 1967 (packHex 0 [
                0x14000000000000ca81282f8b5798b7dc74b75c,
                0x4004a00335d02025a3e74c0e94e736ada2e00d7002fe1181,
                0x8005186e9c5735fdf123000165080c001f3f70f20c3c5e0e,
                0x38206000260e33bdd8a7532a408500093965fcad73fd60fa])))
            (.node
              (.leaf 1968 (packHex 0 [
                0x80000000000095,
                0xf564c6c496c63c27ff3865a26c305028148100df1a784988,
                0x3ac9909507805580106c0c0800352beafed97d0711180003,
                0x5c4040008540e6059f8ebb47c08400086e9459f46c01e202]))
              (.leaf 1969 0x24c4ba0b72be099ae)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1970 (packHex 0 [
                0x60000000000000994545afe08317c68ea,
                0x71010f4114c0b7a7c80802324dbc56c6dbe9aadc0104001a,
                0xb450801512905b0719803480810700258fad50256cec71be]))
              (.leaf 1971 (packHex 0 [
                0x3000000000001c12ff5fb44c46a53c172,
                0x9e011661d7c1bef909040a592309f2e54e2519dc01780030,
                0x5050200052d269015b51ba28c10300024b5c057414b41a2a])))
            (.node
              (.leaf 1972 (packHex 0 [
                0x200817,
                0x8bc724f583208de0084000d962830002fe91351eddcb586c]))
              (.leaf 1973 (packHex 0 [
                0x400000,
                0x204902adac0411d2e09928e3b724439c455ab949040,
                0x2ab48f8979da45c40000037a2040007fa768a8f2d1ce9fe]))))
          (.node
            (.node
              (.leaf 1974 (packHex 0 [
                0x300000000000076c24043a81c1f04e4cb,
                0x339114e1abc17b7789040304938b433c0b7c43280160002b,
                0x505020038e47070d5af0e9dd810300025863c01db586e116]))
              (.leaf 1975 (packHex 0 [
                0x80000000000000,
                0x5852e2f220e071a2a4b2df618018980cffd900cf92a011b8,
                0xd6982011bc803380070e8a080008aa8d785e62827ac80001,
                0xe8304000830f5a541527b1be4084001ed3cadf5da038be8e])))
            (.node
              (.leaf 1976 (packHex 0 [
                0x40000000000106e0d16bf7af464f88591,
                0x36b520631844245c4906000000000000000e8b530de93d2d,
                0x430b56d60bc0928028448e0800797b84008af06d29180006,
                0x1c404001118c80536965621f4084000bb3e2ccf0bd8101d0]))
              (.leaf 1977 (packHex 0 [
                0x100000000000000014c569,
                0x7d1a9f35301193501900055243010002156d1241e6c8ca36])))))
        (.node
          (.node
            (.node
              (.leaf 1978 (packHex 0 [
                0x12c533,
                0xd2e11557b841e4401320036ac301000f35da4db83b199e26]))
              (.leaf 1979 (packHex 0 [
                0x16c058,
                0x25235e3ba4d858401840050d03010016b2fba2f51f9d6f92])))
            (.node
              (.leaf 1980 (packHex 0 [
                0x12000000000013cb64df9178dd2,
                0xda2f3b159ba38c52306121592200000000000006f65342fa,
                0xe0641288a8e13b43603a502288c203800000000000000a08,
                0xdaf840d645cc24df3a833029600c47438619e5acdfcd7f09,
                0x17d1000ea0022ec3050029e81614bfd13fadda00031a102,
                0x8024a1e354a724ea93720000468614002a93e5e57bde628c,
                0x7020a00611f82ba26f9d9ba94089000a32e2d59cd6a53a38]))
              (.leaf 1981 0x10003b90bdd65e606356a)))
          (.node
            (.node
              (.leaf 1982 (packHex 0 [
                0x100636,
                0x611014bbaa56de60072000a8c281000516f9e8c03b5a5d9e]))
              (.leaf 1983 (packHex 0 [
                0x200000,
                0x37fd67032e1bd0702befa1f0c40cb006d9448020,
                0x4ea5ffee17ddcd621c0000fa18200076641858715143478])))
            (.node
              (.leaf 1984 (packHex 0 [
                0x44db22a03c72d64e1c88c023c0061,
                0xc602000a63bbca8932842c6810200021d0178b8dfd5560a]))
              (.leaf 1985 (packHex 0 [
                0x10000000000003c15b7bbb29e,
                0xd2b76788eec489e0c6e0a825e4020005f38cf05bfc6e704e])))))))

/-- Kernel-checked Algorithm 1 certificate for `1922 ≤ b ≤ 1985`. -/
theorem certChunk_030_ok : ∃ node : CertNode, verifyNode node 1922 1985 = true :=
  ⟨certChunk_030, by decide⟩

private def certChunk_031 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1986 (packHex 0 [
                0x200000,
                0xf009d79070424a530b376ef7d22835e84c5a749020,
                0xc0f40e4265a42eae8000348202002aeddd2e5393ae3eb4]))
              (.leaf 1987 (packHex 0 [
                0x3000000000002cf30dd437e3cee505162,
                0xca97196230c253f8c9040eaedec8deac57c81a2401a4003a,
                0x805020011585fb2f9429a610c10300028c52707a93b38518])))
            (.node
              (.leaf 1988 (packHex 0 [
                0x30000000000007b133328a7a799e2917f,
                0x97a113a18a014affc80403e24b6a8e5d63402b54014c0027,
                0x88502001b07711656f7322b2410300512db451f6dc92a792]))
              (.leaf 1989 (packHex 0 [
                0x90000000000575dd2965372138615767a,
                0x3f4b25e3da05f6d0090d87bd3529c0dfc14ad0600264006d,
                0x8c60a001dabe3dca45ddb76d8109001615cd07fc2f4835dc]))))
          (.node
            (.node
              (.leaf 1990 (packHex 0 [
                0x80000000000000708cf98e9f,
                0xa1ec866c4a7c84a044801c74638100029871fa004d9e7ec8]))
              (.leaf 1991 (packHex 0 [
                0x200000,
                0x4302d3e2d00f232e98d667086078002db387020,
                0x20e769b2a905fdf6480000a218200027275e4132102ded0])))
            (.node
              (.leaf 1992 (packHex 0 [
                0x600000000000000814fd69800aae2,
                0x3ec635ce1140fc0062fc8e0800345bc896e5fd111e68000b,
                0x204040000a151a00057ee1b200830005af4d25e7a8f6fd36]))
              (.leaf 1993 0x44064dbd7f3fc1c94))))
        (.node
          (.node
            (.node
              (.leaf 1994 (packHex 0 [
                0x1000000000000001dfa14e494,
                0xb2eb5c70ee378410390014fc238200028682b3b8af2cc322]))
              (.leaf 1995 (packHex 0 [
                0x1000000000000cc919ec6d68ba6e17ea88afb62b438,
                0x10335b6121c00000000000004a5475f459f9dc5df99a5ac2,
                0x6824a00fee61c300000000000000008b5de508608ddbbd2c,
                0x680bf002789182807e0f6cc09f54d5cd4d003e000621142,
                0x16c36707039a179e42000079881400ad5d6a6338bc2ebd,
                0x8820a001f2bbd4353910875c8088000394904f9ed3d66cfc])))
            (.node
              (.leaf 1996 (packHex 0 [
                0x400000,
                0xf251a9f75d422f05a9c4d0680550019af47060,
                0x25bbdc624e11039960000078185000716fd7f6c97cf526c]))
              (.leaf 1997 0x5000dc4dafb8f82852620)))
          (.node
            (.node
              (.leaf 1998 (packHex 0 [
                0x400000000000000035f2973ae608a20ab23f2036400c3,
                0x7c6020005c3f3d86e3082a69c1020016c7095f455daea3b4]))
              (.leaf 1999 0x4dff2a17eca983da16))
            (.node
              (.leaf 2000 (packHex 0 [
                0x30000000000002a4bdceeacadae2d806c,
                0x283311a15180ffef0804035cfae4182537e5fe04012c0021,
                0x4850200148ad3fc8b32562aec103000b324231e501eadaf6]))
              (.leaf 2001 (packHex 0 [
                0x20,
                0x25d26bb11caf737c0c0003be20100053d3536eedad1a4de]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2002 (packHex 0 [
                0x4accac7f62650669d411c033000b0,
                0x2c6020025f01e52085870e9cc102001ce1719ebbc2de0356]))
              (.leaf 2003 (packHex 0 [
                0x8000000000000006f32f078e,
                0xb4251589ae8b83602d000e22e3810003f1bc15d1bb547a7c])))
            (.node
              (.leaf 2004 (packHex 0 [
                0x105fe9,
                0xe038dd40e80336200da001f0c28100061b51807e89fd1bf0]))
              (.leaf 2005 (packHex 0 [
                0x600000,
                0x4d5d8f28324eb422bf01506204e001654c7080,
                0x18e4fe3fae028664e2c000070188000291b40e0225f3bb34]))))
          (.node
            (.node
              (.leaf 2006 (packHex 0 [
                0x300000000000007b0b15013e7cc389539,
                0x68d30f010d40af7b080400913bc6d445aa224c0001000019,
                0xe050200080939d7be2db0c3401030042f39f25c2e4404dc2]))
              (.leaf 2007 (packHex 0 [
                0xe000000000000d839ec93e3c670a49856e0c620825981a6,
                0x4410180000000000000066c5525da37f59d2ccc1ac1b0163,
                0x6e5f1c2832b887439a8702c673d0068000e6c142000a75,
                0xb1abbc71d415740000f10810001647ef673d9f190b980000,
                0xfc30800151be23b8e0b0a7d9c08700032094d8df615cb90c])))
            (.node
              (.leaf 2008 (packHex 0 [
                0x200000,
                0x21022c34cac3d33841567646f18220d42166849020,
                0xfb5963ec0d7d14fa800022a2020003970e13092323e294]))
              (.leaf 2009 (packHex 0 [
                0x1adda7,
                0x1de2cea039aad7a016a00481c301000294feb6c65f272b28])))))
        (.node
          (.node
            (.node
              (.leaf 2010 (packHex 0 [
                0xe0000000000019d5ac11f1e190a2de59e187e2703098287,
                0x20101800000000000001fcae9af2a0e419ec17bb541f81ba,
                0x9f211c293613f67d60f08764d19007d00139018200121a,
                0x3c2cc0d3cc4fd90001338810006ea8e21bb64453db400001,
                0x2c308008901c97e7355f55b88087000238ba36f095404062]))
              (.leaf 2011 0x19c719d5a677fca9c2))
            (.node
              (.leaf 2012 (packHex 0 [
                0x400000,
                0x3b2f1835e10c8fa837ebb56d11614b80f865c8040,
                0x2f66895903e162595400017a184054c2c20a6697ff48746]))
              (.leaf 2013 (packHex 0 [
                0x600000,
                0x678ab78f104e9bf76850cf09a090803e3d07080,
                0x1e759ce253806e9ac00000bc18700027c7c06a60537f0c2]))))
          (.node
            (.node
              (.leaf 2014 (packHex 0 [
                0x8000000000004cca63bcb9f4,
                0xf9208ad7f5378c410bc113e2c48100034060cdf65d46e8b2]))
              (.leaf 2015 (packHex 0 [
                0x700000000000cba1e17,
                0x6ea749d9e267ac5b2f1d42aec34370c90c00000000000002,
                0xc529d34ba35d941807f90616816800b36490140000000000,
                0x7265813a742afb9a432ec05e0013428c1000ec112ab,
                0xdb58f65ef080188002110a10002d6d09e2c7586082780001,
                0xc430600063722f708d481bee410702190b9f8cb2ecfc4898])))
            (.node
              (.leaf 2016 (packHex 0 [
                0x700000000001668678e,
                0x829b78efbd2feab7dd20831c042cce090c000000000000a1,
                0xb136a2016c4c13c7fb07ea18819880dd9090140000000000,
                0x589fabafb8a14c96c9f340688016f70c10006214f51,
                0x7f08ead005001a8002610a100385b8b7d2539a4ca7800001,
                0xf8306000ff6fba646d0b5aef81070004c083cbf591682a76]))
              (.leaf 2017 0x53b3e4b2303ad64f8))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2018 (packHex 0 [
                0x200000,
                0x11465abe0657f2a563b4f307206100200547020,
                0x152fd8589084dbc5e6c0000861820006d66e8bc8a3b353c8]))
              (.leaf 2019 (packHex 0 [
                0x600000000000052485,
                0x76e653dd42259e17e8b11614c80f992080a0000000000000,
                0x56fff03e18d4408b9a22ae0c409d002d2f0e101541e150c,
                0xcb978eebed00250004170a0c00516c26322e594cfcd80002,
                0xf4306002fa48cca3f82a816ac106000b46f6bfd2392be3d8])))
            (.node
              (.leaf 2020 (packHex 0 [
                0x6000000000000fc9e8,
                0x8f5623f3844da93cf9714619e016787890a0000000000000,
                0x22422d5456b0cc0a2004420e00bc803d3f8e1015e8835a0,
                0xa54fdefa35802b0005378a0c0085f11f72f814fef6a80003,
                0x8c406000e4644de32e4ff496c1060006a614f27c1d812afc]))
              (.leaf 2021 (packHex 0 [
                0x1800000000000740ad7781088d4e510,
                0x30f145e31443a8463fe1224000000000000006ddf3163975,
                0x56696a6ed7c06e0018fd0c1c023cd3ef818137ddb6c00004,
                0x7040e003452831acb03e69af408d0011a21c9d5407f0b94c]))))
          (.node
            (.node
              (.leaf 2022 (packHex 0 [
                0x600000000000fb95ae,
                0xea866424a896108b42f1fa2fcc3e784490a0000000000000,
                0x4ad098752a4ebf87dcee50614413b008f980e108d7158b35,
                0xc6b331727c8040800a508c0c00150f42a76ace8998e00005,
                0xec40600440f65024a321d626010600030972b7b7deb62892]))
              (.leaf 2023 (packHex 0 [
                0x14000000000000604584a8809ae49314392c6c,
                0x3683b10234ac202697d91859821ee49698000b300236e181,
                0x800e331dce5251f2d38900011c880c002fabf9027a60c4f8,
                0x80206000ace32f8c5873de8bc08500021fdcacab55622716])))
            (.node
              (.leaf 2024 (packHex 0 [
                0x140000000000,
                0x5a3c58a21200a8d75546a11c62cc3b18380a91224000000,
                0x1bda32a529fe3d75ee2ee7942f030001902f204000,
                0xa088c51d1979db7789ac3b831027000b29a38,
                0x72276615dc2698cb35bea00fe0027da306003f1f08aee927,
                0x618d7a00660008e4285000184827fa5a1d5ce7a0000fe103,
                0xdf4c701a8f3f324ed00001c0618011c80df6bfe351914,
                0x6820c002094525ac98e3593c008a0005f5c3a67b686e2432]))
              (.leaf 2025 0))))
        (.node
          (.node
            (.node
              (.leaf 2026 (packHex 0 [
                0xa00000000000240aaf,
                0x15588224d959dac33851661d8c1c0a009100000000000000,
                0x25b72ff7e4e07f8e3f18d20c409c002cac0e1801530af19,
                0x349a00ea7d80198002390a14002005d7d77ed1ebc5d80000,
                0xe030c000f9ca51acc6b371f0408a000ec6e774426493cbde]))
              (.leaf 2027 (packHex 0 [
                0xa0000000000003,
                0xa0afcd3dbf01f05bd82016a1b41d9011ab59012a8604b8ed,
                0x59a0f6208480598011bb8c0c0170d65a9e61508f62300008,
                0xe4406003f84d8b2ccdbb5900410500024cfe72bb93e6b11e])))
            (.node
              (.leaf 2028 (packHex 0 [
                0x60000000000135585f,
                0x3e73e4cd8ddd7a3331f1fa2fdc3e9fcc90a0000000000000,
                0x3b98a4ce5fdbdf686b0969e14813b008fe10e1094b3046ae,
                0x5d090256438040800a540c0c002d4e53895d65f0ceb00005,
                0xec40600e14e70daeca85eeca810600024be16ec35c47982a]))
              (.leaf 2029 (packHex 0 [
                0xc00000,
                0x599f69c4e97cfb02b3c83717718c21e8233d9890e0,
                0x27ac3561bac9993af000023820c0003d19a0fc6e68a3d22]))))
          (.node
            (.node
              (.leaf 2030 (packHex 0 [
                0x60000000000017c0d7,
                0x25eeb47de2a0c7ed23f14619f016903080a0000000000000,
                0x1579246f819cfa4ec0e8d20e00bd003d738e1024a3460db,
                0x6a659998d9002b00053a8a0c023b3ceaf6899be25b880003,
                0x8c4060011b7b79be4abde33d81060004974e99545432cdae]))
              (.leaf 2031 (packHex 0 [
                0x6000000000000bd683,
                0xc4aef68e4b71d4b223711814d80face480a0000000000000,
                0xc5d16de597bf9d8a0e0460c809d802d5d0e10071cbd54b,
                0xab15711711002500041a0a0c005c756b565f16004ad80002,
                0xf4306000fa87331d8e491ae341060009d5a3e44c5bed1e44])))
            (.node
              (.leaf 2032 (packHex 0 [
                0x123637,
                0xa1e52a3fe0f9c78012000311830100041398c54aed5528c6]))
              (.leaf 2033 (packHex 0 [
                0x20,
                0xb12b40791972d6ca4000576201000297ce6ccbb32c94be]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2034 (packHex 0 [
                0x7000000000058e64acc,
                0x2173c896e934548e9320a320843659090c0000000000000b,
                0xed8f85a1ff2af90a60ec0618c19a80df3690140000000000,
                0x4005b9c14bff235aecb5c06900171a0c100309320a4,
                0x13af84585a801a8002640a1000e64bf62173f9f3dd180001,
                0xf83080015af1ea22e3bc671a4107000451697ae00bb35b86]))
              (.leaf 2035 (packHex 0 [
                0x7000000000006701722,
                0xcf96b38fbea3b05f631d62b2c34bbb890c00000000000005,
                0x3b436d54918a50fc64865616816980b4e090140000000000,
                0x9290109cc43335f5beddc05e8013630c100547fd7ed,
                0xb51bed8ff600188002140a10007956047a3655b9fd300001,
                0xc83060000096963b402a7b9f01070002d076656d7182306c])))
            (.node
              (.leaf 2036 (packHex 0 [
                0x100000000000002a4d4d13239,
                0x18107ac214fc865069c03aad04020008b03fe0e497ab22a0]))
              (.leaf 2037 (packHex 0 [
                0x600000,
                0x1c38d1e96ca0dc51b92d8c309a091403edb07080,
                0x21fd15b66568b80a900000be1870002eb8729d7af426fde]))))
          (.node
            (.node
              (.leaf 2038 0x7bb9ee86a5fe8d962)
              (.leaf 2039 0x20ce7350c5c7c1726))
            (.node
              (.leaf 2040 (packHex 0 [
                0xe00000000000247f89246ad1ffeef672b44c62743100290,
                0xc8901800000000000000f97c06dd5517a316b0a66c1f81bd,
                0xa11b1c28f59f0674e46d9741f32007e0013c2182001ad3,
                0xb404ba7d3c5c4200013608100098480af556b29b2b880001,
                0x303080016d3366a04884e1ce00870002cbcba78580366b2e]))
              (.leaf 2041 (packHex 0 [
                0x80000000000000119154ec6c,
                0x4afedda1353d841039e0157a63810005312b9924586df17e])))))
        (.node
          (.node
            (.node
              (.leaf 2042 (packHex 0 [
                0x205805,
                0x7d0cee819a6497200d8001e842830004d47d5e85b39f3e2a]))
              (.leaf 2043 (packHex 0 [
                0xe0000000000005f0877fb954922ae5ecc9f9620c26001ad,
                0xd71018000000000000007f2d1b7cd52e0a5dd37bdc1b0166,
                0x70041c287eed03786a20019c7dc0069000e981420001da,
                0x388c0a449f395d0000f30810006a2599cbc12dedd2d00000,
                0xfc3080003c7a99415a2c232840870002529be8e2bf18c6f8])))
            (.node
              (.leaf 2044 (packHex 0 [
                0x10000000000011c874d6d8e43,
                0x489ae4c302728c610fa11aad04820002df1bbde9ba116b96]))
              (.leaf 2045 (packHex 0 [
                0x600000,
                0x37f0d5d5f2e91eba30950306404ec016b3c7080,
                0x2f207f05d7c5e6c7c0000072188000a49ca1ac2b980dd36]))))
          (.node
            (.node
              (.leaf 2046 (packHex 0 [
                0x300000000000452e76b96bfe7d2db2513,
                0xb0e916a1de41c951c904150e36c7ea0f79521ca401780030,
                0xf45020007dc1fc9201f79735810300028cf9363203309c40]))
              (.leaf 2047 (packHex 0 [
                0x200000,
                0x44fbd2e4e084528fa965d83f71ae26082ab3149020,
                0x4530ed27a6c511df5400027220201867e378ef4033095b0])))
            (.node
              (.leaf 2048 (packHex 0 [
                0x206890,
                0xd095829170d2b80082000d44283000356c3fe961a896fcc]))
              (.leaf 2049 0x207b91a39870b927e))))))

/-- Kernel-checked Algorithm 1 certificate for `1986 ≤ b ≤ 2049`. -/
theorem certChunk_031_ok : ∃ node : CertNode, verifyNode node 1986 2049 = true :=
  ⟨certChunk_031, by decide⟩

private def certChunk_032 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2050 (packHex 0 [
                0x800000000000000021713b5f11bb2298db94e03c400e8,
                0xf0606000621dade7684c43fa41050002ce51cb9218f8e16a]))
              (.leaf 2051 (packHex 0 [
                0x200000,
                0xad3c3669b6a34dbee5a90bb2b270401865df149020,
                0x2ad5cd60ba96abb87c0003c62020028946bcfc3a909ed9e])))
            (.node
              (.leaf 2052 (packHex 0 [
                0x40000000000000002a2f165dcb24e26b42ffa037000c7,
                0xe0602000da236676765eedc2810200028c83b24a971bac42]))
              (.leaf 2053 0x100029e85619b85c9faf6)))
          (.node
            (.node
              (.leaf 2054 (packHex 0 [
                0x30000000000008c4853195854a2180e40,
                0xf9df17c20142022c89040b1b8ebd5fe15738f490018c0034,
                0xec50200099193615ba39bbbb41030003d823e0527ae6e064]))
              (.leaf 2055 (packHex 0 [
                0x90000000002abf42b4feae37c826121ef91c130e57d8ac,
                0x3a60a100000000000061632f3cdae27ed60ea7073662bc39,
                0x403529d121c0000000000000811a3182732cd434a7d24c42,
                0x702550106911c3000000000000000097b993087452e91594,
                0xe780c20028861828080a2d8decad6caf7d1003f000641142,
                0x802869819c0195837c2900007b881418ad3b523ca73ff8b1,
                0xa8208000be1575d15a14786a408900869d16c14606d088f0])))
            (.node
              (.leaf 2056 (packHex 0 [
                0x5000000000003335a1,
                0x5230aff49095ccb7e5318a21b022e2149080000000000000,
                0x1b5c11a6e1331279f6f74e0d40ad80352d0e0c009b29ce7,
                0x2b9893c174001b8002888a0c0047b59f01a7608aec180000,
                0xf43060052dd281862de40b1f408500063414e4624e49ce02]))
              (.leaf 2057 (packHex 0 [
                0x140000,
                0x3c656ea55d16c597ec7729fc3983f7027bd32020,
                0xcf7c5de3b97dd0f8bfd780be0026f0181,
                0x800d3a4e497eb4c3fd36000131080c00664944b8ad9f8901,
                0x70206000301fe6fd018ea6ce408500223581a975df6e5d80])))))
        (.node
          (.node
            (.node
              (.leaf 2058 (packHex 0 [
                0x200000,
                0x6ae054bb2719d999fde49a67d18621382214c09020,
                0x1db92b539b799b4b0800022e20200037dbe4a1a1a4197c2]))
              (.leaf 2059 (packHex 0 [
                0x800000000001774f4e396f07,
                0xe7df0af1cf5f8dd13d016dc3a481000223ca85399b707210])))
            (.node
              (.leaf 2060 (packHex 0 [
                0x400000,
                0x14ef862d5b15bb08c389902f0e40fa809b9848040,
                0xebbab56e591d2664000012a184000ec55aeff4416e514e]))
              (.leaf 2061 (packHex 0 [
                0xd57a7a692839c92b6fc3402700070,
                0xd860a0050782ecc56d03891d81080002acd6ff4894084934]))))
          (.node
            (.node
              (.leaf 2062 0x1cc78c68bf87051dc2)
              (.leaf 2063 (packHex 0 [
                0x1000d8,
                0x66dc57cf198af86005e0007b0281004d9740b64b78804f76])))
            (.node
              (.leaf 2064 (packHex 0 [
                0x80000000000004,
                0x79f3bfc3e4ac0518e3f11e1c01e8012a07900c60367d91f,
                0x4491697ae0003c8009398c08004814e5f774f714a6780002,
                0x483040010677deadd30d15738084000ce0f19fb8781883c8]))
              (.leaf 2065 (packHex 0 [
                0x108c68,
                0x61f0ccf0b25064400e400219c30100029c4fd5ddd933f436]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2066 (packHex 0 [
                0x101305,
                0x7dd8a4e09f4873c009800112c2810002bc33c4fb93b48a82]))
              (.leaf 2067 (packHex 0 [
                0x600000000001747c22,
                0x8cc674aa0522eb853b11e02c7c376cf090a0000000000000,
                0x7ce4ebf567c2611bc076fc21381288081e38e125097ecdc9,
                0xdabdcf0903803d8009830c0c007389548560d30c95980005,
                0x904060069294fed4f7ff1d7141060011e7ee79e7af3feb24])))
            (.node
              (.leaf 2068 (packHex 0 [
                0x1007d0,
                0x634a35275e220d40078000b922810011caf18d4f2bad994e]))
              (.leaf 2069 (packHex 0 [
                0x20000000000000002e8ebc,
                0xe73f98491a944ef0146003cea303006ac55f5f369fa6c636]))))
          (.node
            (.node
              (.leaf 2070 (packHex 0 [
                0x12000000000021b5d59da07be86,
                0x27606d150be3a45528670f89220000000000000cefa7b8fc,
                0x906e934597dac943703c20245f4203800000000000000afe,
                0xef8b209fa2b231bcce83402a600cd623861871eae55c106c,
                0x97c34200f000243e3050017b732eecdd238b9da000332102,
                0x80055bb2b15d63a468f2000048061400a19b56a0dce32483,
                0xc820a0003e94b8b0a5974e98c0890002af1ba8be78611506]))
              (.leaf 2071 (packHex 0 [
                0x8000000000000eecb7b12655,
                0xf2787f11e92388d0a9c08123840100119b0a237c8aea6200])))
            (.node
              (.leaf 2072 (packHex 0 [
                0x140000,
                0xe0185ddadb856f71b18872f43d044e02da182020,
                0x3beb765b6eb30477491f580cb002b7b181,
                0x800105439b7d9bc2cf8c00014b080c00f2093b535b11f31d,
                0xc8206000ac909c9d86d9cf39408500023901e90f78a520ee]))
              (.leaf 2073 (packHex 0 [
                0x800000000000912e755d4062,
                0xd0da322649308c91160125cea481000864b1ae2049f099ea])))))
        (.node
          (.node
            (.node
              (.leaf 2074 (packHex 0 [
                0x100000000000019c1f4de8c88,
                0xd98136f6770b88c0a7007db884020005f34a74aee6000912]))
              (.leaf 2075 (packHex 0 [
                0x3000000000017b81428ac7285c77fff34,
                0x1f1d198234c25affc904123e648d633738816cf401a4003a,
                0xd45020019a33e139f9b85cfcc103009d32c10655d36af6b8])))
            (.node
              (.leaf 2076 (packHex 0 [
                0x200000000000000013c6f7,
                0x6efd10cf7ff4ebf01c60068e43020006f7f3fd894a0809e0]))
              (.leaf 2077 (packHex 0 [
                0x200000,
                0x4be11a9bb861076ea0922908a07e4031ab07020,
                0x41fdc817abf10d02580000a818200079a092123d9168918]))))
          (.node
            (.node
              (.leaf 2078 (packHex 0 [
                0x20,
                0x355456694c99ccdfa00003402010002028273bd547c680a]))
              (.leaf 2079 (packHex 0 [
                0x3000000000001eee2cc21a8e147674ad3,
                0x83f31721ec81dfeb490411e5017cd4273cceb11c01800032,
                0x8450200749c18c8691ed39eac10300044d5c800f64623db6])))
            (.node
              (.leaf 2080 (packHex 0 [
                0x400000,
                0x2004046e2aac828ab0ef3b080071c029c407040,
                0x3b514eda129cc2e92400009a18500075ffa9ebf1668d46a]))
              (.leaf 2081 (packHex 0 [
                0x400000,
                0x761d1b9efa83333d294a706204e00164d87060,
                0xddc8922bb5c3a55a840000701850055d7b7dc81028575c2])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2082 (packHex 0 [
                0x200000,
                0x48ee752d608f34165967a56f12816a411fe5c8020,
                0x6eb4b2df51d7b28a7c00019618207bed11e337be3397084]))
              (.leaf 2083 0x40e5cb3d751cbbbae))
            (.node
              (.leaf 2084 (packHex 0 [
                0x10000000000000025c422b2e3,
                0x37ce37bef0b6849043401b98638200093b968290198bd65e]))
              (.leaf 2085 (packHex 0 [
                0x900000000000048e92c3f6291704b2b7d,
                0xb8ab142198415f38080c0a69f24723c880d492bc01540029,
                0x450a002efa46c4640c8d95581090003a6a337ca46f9169c]))))
          (.node
            (.node
              (.leaf 2086 (packHex 0 [
                0x8000000000000001876fe518,
                0x418080b7f30f83702d800e6223810003b4c2aec2f2d6a8d0]))
              (.leaf 2087 (packHex 0 [
                0x152ee3,
                0xdaee305391ce21e015e0043ec301000244627f3416edbc2e])))
            (.node
              (.leaf 2088 (packHex 0 [
                0x80000000000000,
                0xb307eb3b6124b85fbe9deae1e8226016bd0900ca457cd3a1,
                0x2d0a1f796e0042000ab58c0800134eb7e164b5ca72280002,
                0x843040007b0d4f6b629edb134084000216e043c67b24ea06]))
              (.leaf 2089 (packHex 0 [
                0x1000000000000d2fa780255e7,
                0x719efc3a7dc18c310aa111f7c4820002b9fd8f839fac4fa8])))))
        (.node
          (.node
            (.node
              (.leaf 2090 (packHex 0 [
                0x80000000000006,
                0x8bcff2521533802191c2b4a1f42398181a4100ca394e4a5b,
                0xe03e1e735d0044000b2f8c0800cbf24f1739b8d028e00002,
                0x983040002c644a1eaac6283cc084000b49f8470314a344ca]))
              (.leaf 2091 (packHex 0 [
                0x60000000000000297c194ecfb2d55,
                0xe37fb56e140133808a308e080065e9fcfcf013a02cb0000d,
                0xdc4040015f5f8896ce32941f41030004815f590c8c88ec2e])))
            (.node
              (.leaf 2092 0x1000ca35696a7b2989512)
              (.leaf 2093 (packHex 0 [
                0x1,
                0x181f1c763c04381627e2252c5e3d85be074f7,
                0x4921c0000000000005223bdbad2dc737fa1a5ddec3483870,
                0x20b4220300000000000000009decc9ff8166b12d3d0a8115,
                0x492618289e9e8048ade44fe8ff50055000a3a142000190,
                0x75d2c591bb73610000b68810017040b6b9dfacb859e00000,
                0xcc3080011b5f6dc11b81255ec08800064432241193f3ba4e]))))
          (.node
            (.node
              (.leaf 2094 (packHex 0 [
                0x800000000000003562dff58f,
                0x7e340b30eea084403ce0175fe3810010c7d45045fbd78c10]))
              (.leaf 2095 (packHex 0 [
                0x8000000000013a392f44b283,
                0x9ab0cf6835e58d3129c1496f24810004fc51e2231e638ebe])))
            (.node
              (.leaf 2096 (packHex 0 [
                0x200000,
                0x6fc778d051a92447a256ae50aa0a840502f87020,
                0x1f005c2a2e72c768400000d61820004752b36061dada2c2]))
              (.leaf 2097 (packHex 0 [
                0x8000000000000aad622b1843,
                0xb3f413a8554188609d20717de4010008593281312247697e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2098 (packHex 0 [
                0x4211443dc8df37bef0ed40260006b,
                0x6c6020005eef56541de5c77941020006eee0b9d9e3cd6502]))
              (.leaf 2099 (packHex 0 [
                0x30000000000011617d41ed5e97fcac5c2,
                0xee9915c1c501a19c09040baca4cba82d2df71520016c002e,
                0x4502001358490c3139ca77541030002785267ffdb1f85bc])))
            (.node
              (.leaf 2100 (packHex 0 [
                0x500000000001033f89,
                0xc28eeda3627c69dc5471dc2bf8365f089080000000000000,
                0x4fa8354cef9d701f5f957a0f80d6804bca0e0c03a6297bc,
                0x1db5fbec6002080034d0a0800054ca31b9596e7ac300001,
                0x24304000f551138840f3c85440850003d3429ce3cc27a5b6]))
              (.leaf 2101 (packHex 0 [
                0x80000000000000,
                0xa0c0df1646ffc18d6dc336a18c19e00e286100c133f2adef,
                0x54efdf5e2780358007810a08003fd2dd3347be7236b80001,
                0xfc30400086fff23eb29d0c4f80840003346585b3519a906a]))))
          (.node
            (.node
              (.leaf 2102 (packHex 0 [
                0x8000000000000022002a0c4f,
                0x585fd8210b9884b046801ddda3810002d67c49711bcb4e1a]))
              (.leaf 2103 (packHex 0 [
                0x80000000000075,
                0x6688df37747c0fe0604f81a2a035d02ff99920dcc5be86c9,
                0x9ddc836313805c8012be0c08014ad11f87187e2250d00003,
                0xa84040014374eaed046bb926c08400194806de975ae17686])))
            (.node
              (.leaf 2104 (packHex 0 [
                0x80000000000076188500d61a,
                0x5ef8cb2c57a78e0142817869e481000284d4fb493d73ef08]))
              (.leaf 2105 (packHex 0 [
                0x4000000000000000428a0c64b9aa915973c1603bc00e4,
                0xd46020029952d778c9e86e20c10200032c26e499140549c8])))))
        (.node
          (.node
            (.node
              (.leaf 2106 (packHex 0 [
                0x10092a,
                0xe4413b2a63769c60076000b58281000626722bf6331e4964]))
              (.leaf 2107 (packHex 0 [
                0x10052b,
                0x4ca85838c9a5094005e00079828100028c6bf9712ac6d096])))
            (.node
              (.leaf 2108 (packHex 0 [
                0x60000000000001edc1d423fc036690d80,
                0x9a050e20f700980f880801043bc62ee1297b425c00f40017,
                0x74508004ff6b91baf4311a97410600022767f4bcfb4bb450]))
              (.leaf 2109 (packHex 0 [
                0x30000000000000003cf221,
                0x303302bd5e07fff0202008196304000d9a2e72744556128a]))))
          (.node
            (.node
              (.leaf 2110 (packHex 0 [
                0x800000000000012dd582b8e9,
                0x4fd03e9dc3685104e6023a1e38100045a63e9bafeb79022]))
              (.leaf 2111 (packHex 0 [
                0x8000000000000105cf6cc64f,
                0x1e2ecd41c45287207e204eb624010017a40c10ab8dfa38e2])))
            (.node
              (.leaf 2112 (packHex 0 [
                0xc000000000003493ce,
                0xc8c6c4dbb719361ebfb19823842613489140000000000000,
                0x238b11f95b934543cc88aae1100f5805eef0e2010f148148,
                0xa9ac6087bb80350007658a1c018dbb351c03c09f9ad80004,
                0x9c40e0016d1c8b8b968f149e810c0004c99962c96ae2fc02]))
              (.leaf 2113 0xcc29f9bcd2ea66a26))))))

/-- Kernel-checked Algorithm 1 certificate for `2050 ≤ b ≤ 2113`. -/
theorem certChunk_032_ok : ∃ node : CertNode, verifyNode node 2050 2113 = true :=
  ⟨certChunk_032, by decide⟩

private def certChunk_033 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2114 (packHex 0 [
                0x14000000000000de79fc1d4726fb67444540fc,
                0x3803d7025b2d2021629cf609fadfb6f94a900b900254b181,
                0x800878b26e71641bd012000127080c001d0de36484efc8ea,
                0xb020600077908e14811ec03a00850004258dc10e33eb3bda]))
              (.leaf 2115 (packHex 0 [
                0x140000000000,
                0x1b278d36189bcc4e962c7e5962e03d783bdca1224000000,
                0x1bc79b8dba830568b611d12c30031c01a858204000,
                0x1cb3b944bdc515648e2593832028400bc0038,
                0x766a5cde19d2c7d43990e01040029a430600a839d5c8f8e2,
                0xe286e800680009382850002c75639ff92673a3a000105103,
                0x2f21b32852633c12cf00001c86180097febf5a3383b7f2,
                0xc820c0015fb53307edb1911a808a00020aebf00b9ae7be92])))
            (.node
              (.leaf 2116 0)
              (.leaf 2117 (packHex 0 [
                0xa00000000000577ac1,
                0x47619797162822942871701ec01df3249100000000000000,
                0x1a1967ba948d898f1db5fa0c80a1002f060e1801287d043,
                0x7bdb253716801a00024e8a18008e762bfd893e06feb00000,
                0xe430c008a79616bcb9d02109c08a00034ddc1634b2f2b310]))))
          (.node
            (.node
              (.leaf 2118 (packHex 0 [
                0xa0000000000001,
                0x766d211a42d46904e89fa361c01ec012df810137b5fca870,
                0x33230868b2805c8012aa0c0c000f7a748ec889406c080009,
                0x38406001fc1d988508516e6dc1050002895a6df263669bfa]))
              (.leaf 2119 (packHex 0 [
                0x111454,
                0x396e864176a0f52017c004e6230100039d3dfb662c5cfe42])))
            (.node
              (.leaf 2120 (packHex 0 [
                0xc00000000001023d91,
                0xb1c70c25a28f4547c9919a239426320c9140000000000000,
                0x54e202b98b29a53e2925261100f6005f2c8e202da75d9ae,
                0x347e6cbf8280350007690a1c01b37d846e77c6c6ca680004,
                0x9c40e0009dc0ddac330bc11b410c000230aaaa2c838f213e]))
              (.leaf 2121 (packHex 0 [
                0x100641,
                0xe8234f084c0a9b20084000d7a2810012c76f066accd0c716])))))
        (.node
          (.node
            (.node
              (.leaf 2122 0x10009e0be56ddb2f7f2a6)
              (.leaf 2123 (packHex 0 [
                0x200000,
                0xdc1234c1aae23db37cc1b0760644021e587020,
                0x128190c5aba7808cc000008a182000298db01cda4b54fe8])))
            (.node
              (.leaf 2124 (packHex 0 [
                0x600000000000013d5c53ba51f694e9862,
                0xaf2b0e20f8009905c80804740042beeb3a8914a400f40017,
                0x8c506000f5680d80e2b87a0081060002c1a760692a148482]))
              (.leaf 2125 0x40002d3605a24dd91253c)))
          (.node
            (.node
              (.leaf 2126 (packHex 0 [
                0x80000000000006d7b24186bf,
                0x66647c5248da88a0a3c0799364010015ebdc61755e598344]))
              (.leaf 2127 (packHex 0 [
                0x56672dd1b0effb1f0108c02840076,
                0xc46020004f7c9fa78fc79e74c102000547111aa3d46686ba])))
            (.node
              (.leaf 2128 (packHex 0 [
                0x30000000000050d6bfcc2588ea3bdb6bd,
                0x8c911b426c42c0dc09040be053e4118c8ba289c401c00041,
                0x30502000ffd41a75dbd4e0cd4103000ce23486e33c0f7f6a]))
              (.leaf 2129 0x1272fcf357993e1d04)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2130 (packHex 0 [
                0x80000000000007,
                0x5ac832e1b50393d4c61e4ae22028581dae6100ceed55002a,
                0xf4d5586b4e004a800d110c080039a38c4f4870f538880002,
                0xe0304001cd2a157651238604c084000baa3284c1b01a521a]))
              (.leaf 2131 0x38b68cab69973ca12))
            (.node
              (.leaf 2132 (packHex 0 [
                0x400000,
                0x55410caeb2f1a90ed9796107c06c00266007040,
                0xaf76e1b5aa0e65b940000941850003acd4948163a20b2a]))
              (.leaf 2133 (packHex 0 [
                0x600000000000001fa823dce239a74,
                0xa2fec086134120807c330e0800d97f28206d2d3c2e18000c,
                0xe4404000b644d3d2423d4fe28103000223c2d7e6e9c37540]))))
          (.node
            (.node
              (.leaf 2134 (packHex 0 [
                0x80000000000000,
                0x3dd240ae0461644df4dbc3e144138808de48e0c081cb2128,
                0xb7feb8a7cf802b0005478a080013c3f0ee1e93379c600001,
                0x903040000012d1109ad9870900840004d23601d47f820718]))
              (.leaf 2135 (packHex 0 [
                0x5000000000046c61a7,
                0xcb6eaaef652836bb19f23237544fbd3c9080000000000000,
                0xdcaecd74948d766b5a27f611c1018066e68e0c04410fb48,
                0x85c34c73a480258004260a08003413f9ae36d4ebe3100001,
                0x54304000fe046d50b7cc4277c0850019261af79bdb739a26])))
            (.node
              (.leaf 2136 (packHex 0 [
                0x30000000000107db940172560345e4d92,
                0x7251fa2fd83e911890420852b7dfcf7f3e9509402040052,
                0x586020003ad5eeee3a7c6118410300024159c7bd80e6883c]))
              (.leaf 2137 0x3c5997e208b80ae88))))
        (.node
          (.node
            (.node
              (.leaf 2138 (packHex 0 [
                0x400000,
                0x601285c62248c4cfba96a6010fe12380c84348040,
                0x18cd5dd39b18bc48ec00015218400517fef1104e03bb496]))
              (.leaf 2139 (packHex 0 [
                0x1,
                0x3677085ae8338e3c2959c6b5763e05d4877f8,
                0x7121c000000000000250a88817d7f26d95e7ac1ac3503930,
                0x216c22030000000000000001ffed7b6597d277fdf79d8118,
                0x4a7d182844f957806e740c447970055000a60142001fac,
                0x41e60c56a352980000b88810004d193f4bd7086fa1c00000,
                0xcc308000757a5f532e3559094088000310f3f86c4cfb409a])))
            (.node
              (.leaf 2140 (packHex 0 [
                0x207de2,
                0x9a7e3021bd725c400ba0017d0283002b70ff12e0066da93a]))
              (.leaf 2141 0x30005d2d233244e0ee012)))
          (.node
            (.node
              (.leaf 2142 (packHex 0 [
                0x80000000000000,
                0x25b405dfcedb9d8a3ed3ffe16816a00b547900c2685341d5,
                0x74ec682e6980300006580a08009a503c49621bae15c80001,
                0xc4304000a43732f026a1e55cc08400020dd016b910e47fa2]))
              (.leaf 2143 (packHex 0 [
                0x20,
                0x2b7f496156dec008ec0003bc201001129f6d7059d2d72ce])))
            (.node
              (.leaf 2144 (packHex 0 [
                0x40,
                0x433ed84bec79f7a3680004c820300024424c360b56fd8c0]))
              (.leaf 2145 (packHex 0 [
                0x8000000000001f,
                0x47844d3a3fedeeb31d4d8a62542dd024b07100d5c32e7f6f,
                0x1aaeaeb4cc8052000f508c0800329978ceb73d57d5800003,
                0x303040009f29042bf5fe0596c08400030f7134fb6b4326c2])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2146 0x1001550f591880f18c55a)
              (.leaf 2147 (packHex 0 [
                0x80000000000001,
                0x647eaa122b24d6ed6a1eca1e021e816339900c3ff82be11,
                0x5b56dae2da0041800a818c08003a4ca40ccb6b516cd80002,
                0x7c304000ad069071032dd59fc0840002864f678d6e394afa])))
            (.node
              (.leaf 2148 (packHex 0 [
                0x200000,
                0xf122c16fd23922c4fb28630a409d8047e707020,
                0x1c7ef0d8775ab988100000ca1820002974fd5f08a5bfeaa]))
              (.leaf 2149 0x100041184dfc5e82568de)))
          (.node
            (.node
              (.leaf 2150 (packHex 0 [
                0x200000,
                0xb4d2024520e29edbd2e3710a80a5404dcbc7020,
                0xb7a46b1938ee3c1780000d21820002a7d959150ca9fda2]))
              (.leaf 2151 (packHex 0 [
                0x151277,
                0x1e69d86aef0d984013e003a363010028624537f4b58537b0])))
            (.node
              (.leaf 2152 (packHex 0 [
                0x400000,
                0xc89a582bb449594899df23f2f1f42ef43ca0e09040,
                0xc309d91ca895dbd240002e62040009a9e29ff00bb3160a]))
              (.leaf 2153 (packHex 0 [
                0xc00000000000000418e75492975e9,
                0x682194a20dc0b7803a828e100509637335178da0dc800007,
                0xcc408004621b4e3a325d7ddf4087000583cda3757fb6a820])))))
        (.node
          (.node
            (.node
              (.leaf 2154 (packHex 0 [
                0x10024e,
                0x496d8415497a1060080000cce28100032237e9757ee534e2]))
              (.leaf 2155 (packHex 0 [
                0x11a386,
                0x26bdfd6d2b63062018a00535e30100260078eda9eb561ece])))
            (.node
              (.leaf 2156 (packHex 0 [
                0x400000,
                0x3589c3e2a622bcb58b5c706004c401584c7060,
                0x1c663d91a81ac9f18c00006e1850003476b2848d0d11312]))
              (.leaf 2157 (packHex 0 [
                0x200000,
                0x1be3406b0d10dfafdff4030800700028bec7020,
                0x1094a84013f83e8804000098182000dfcc38cea30d87472]))))
          (.node
            (.node
              (.leaf 2158 (packHex 0 [
                0x19a6d7,
                0xbb911832584ab400188005284301005129d21037b96299e0]))
              (.leaf 2159 (packHex 0 [
                0x8000000000000cf12cc6b05c83ac48,
                0xdd2262a25c2e58255ff900c000000000000000a5a8d929a4,
                0xf49778b5b4c052800f860c08004d83ed99dd6f98c3980003,
                0x383040001d13352f008964e24084000316bef7cefeac7a0a])))
            (.node
              (.leaf 2160 (packHex 0 [
                0x6000000000000000407171df44bd3,
                0x6f6c366a0e80c30040ae8e080008f42ad99bb6d349d80008,
                0x5840400100dc3447bec153dd0083000a1394b063470c9988]))
              (.leaf 2161 0xb83bf97bfcc7843b2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2162 (packHex 0 [
                0x1200000000002095f728dd4ed76,
                0xe751b173b023bc58306d365922000000000000039b9a769f,
                0xe20507326ecf2343883e002643d2038000000000000018b1,
                0x5d23b54b0cd528abb783502b800d6823864fad390b809788,
                0x18499c00f400259430500505a94da71a763364000034a102,
                0x80443199f0eb615de658000049861400972b84908db4f092,
                0x3820a0004e2e70696014b495c08900046b371e8ff4fb08e8]))
              (.leaf 2163 (packHex 0 [
                0x5000000000003c93db,
                0x8cc7df0bd59f75cca6d1cc29cc31f7449080000000000000,
                0xcdc4e170a29c63fed3cb720f00ce0046c40e0c0336ed0a0,
                0x3439ea960c801f8003218a0800120369ebee37b07b080001,
                0x18304000ef4b72fc7ee3460dc0850002123e111b5400d952])))
            (.node
              (.leaf 2164 0x10003db34c10082076aca)
              (.leaf 2165 (packHex 0 [
                0x300000000000001547a5766d5,
                0x2b0621d061f858057202a786387000852d838f0a61c1d7c]))))
          (.node
            (.node
              (.leaf 2166 (packHex 0 [
                0x200000,
                0x3610013a0bc18b274427ffb0d00de807fb908020,
                0x93de53d9d76b542a000010c18200021140cc10aa2a90fe]))
              (.leaf 2167 (packHex 0 [
                0x800000000000000ef7a9a879,
                0x22c30406526c84c047201e4cc3810009d899cbbc3d92fd22])))
            (.node
              (.leaf 2168 (packHex 0 [
                0x300000000006d32b813208b349ac0da2a,
                0x7b2121c346848d62890436977e27503270e8846c0224005b,
                0xc60200136044f2a4eb7571d810300034bc88e1d36c14766]))
              (.leaf 2169 (packHex 0 [
                0x8000000000000010ae7b8907,
                0xecf8ace365f583d034c01278a381000a8492690635119798])))))
        (.node
          (.node
            (.node
              (.leaf 2170 (packHex 0 [
                0xc0000000000002c,
                0x2a3d2d59d3cb4280bbf0161d820f81533d10140000000000,
                0x94ee5266e89aa439e8f740818020af8c100243b8a17,
                0xb7ac171c89801f8003260a1000bfe0604ac45dc149380002,
                0x6c30600032444f104446090ec1060006e224ae76c585838a]))
              (.leaf 2171 (packHex 0 [
                0x117f25,
                0x4fd2cdb2ef2f53200d6001dea281000534e36b7fd998fb90])))
            (.node
              (.leaf 2172 (packHex 0 [
                0x300000000000015e955ee8fd2a8d85390,
                0x312f0f2112c0b5a2c8040219f7d961a0793915cc0104001a,
                0x5c50200112976ca5f0eaff1c01030006e963257f551981c4]))
              (.leaf 2173 (packHex 0 [
                0x600000000000039e0dfcfaa590ee1c2c0,
                0xdbe70fc12280c74bc80800b64dc4a7052fe1a9cc010c001c,
                0xc5060097d1bdbf74a61a6a501060004fc032d0a219706d2]))))
          (.node
            (.node
              (.leaf 2174 0x236fa13a9347fb220)
              (.leaf 2175 (packHex 0 [
                0x60000000000000017ca39294a0ddd,
                0x4acc096e0cc0a2002f998e080014b92fe8e0e94dc3280006,
                0xcc404000129d7c20f5b6e704408300033017abe988dbeeb2])))
            (.node
              (.leaf 2176 (packHex 0 [
                0x80000000000000002eb1d5c04a2c9e20fee02033c00b4,
                0x846060012afdfae3a33b3a0a410500022194f2da3599942c]))
              (.leaf 2177 (packHex 0 [
                0x5000000000007cc45a,
                0x8a974fd6791a19a1cef1c228902f83309080000000000000,
                0x596a60936dfc69266f74520ec0c90043f50e0c0257d48c6,
                0x5ce5e6c5f7801f0003098a08001696e07c591f10b6900001,
                0x143060040adbae378adad7a4808500053299fc3ad4d47868])))))))

/-- Kernel-checked Algorithm 1 certificate for `2114 ≤ b ≤ 2177`. -/
theorem certChunk_033_ok : ∃ node : CertNode, verifyNode node 2114 2177 = true :=
  ⟨certChunk_033, by decide⟩

end Papers.arxiv_2406_06191
