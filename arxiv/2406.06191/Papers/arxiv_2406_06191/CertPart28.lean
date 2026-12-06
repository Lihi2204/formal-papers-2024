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
# Algorithm 1 Kernel-Checked Certificate Part 28 (`6530 ≤ b ≤ 6849`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`6530 ≤ b ≤ 6849`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_102 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6530 (packHex 0 [
                0x400000,
                0x41ff37381cd558866fff43fbb21a34104805048040,
                0x10e9de331657574a440002e21840002001105bc643a81fe]))
              (.leaf 6531 (packHex 0 [
                0x40000000000000002921f0039dbc1528ab7ee038800d1,
                0x486020006e307bcee65c748bc1020008341ab634a89a5cd4])))
            (.node
              (.leaf 6532 0x219309a75f7fe2064)
              (.leaf 6533 0x20002117d4e72c2c9b4e6)))
          (.node
            (.node
              (.leaf 6534 (packHex 0 [
                0xe00000000001637,
                0xeb0b1470663a97a0164664086290837a190180000000000,
                0x15c3f8388e728a7ab252298c30031d01a9051c28000000,
                0x1a295b252cdcd4e8be81180c9002aef142004224,
                0x6b0b56487b2a2200022b081007954173d386bb7eb9700001,
                0xc03080016c038b91a7c521258087000240e379c8c9fa69fa]))
              (.leaf 6535 0x919b2cc1a8717ceec))
            (.node
              (.leaf 6536 (packHex 0 [
                0x40000000000000002ea74cb798fee316858ca03e000f3,
                0x606020012552ccf13d64f99f01020036d9d3972d2f579640]))
              (.leaf 6537 0x280581ea3c0402566))))
        (.node
          (.node
            (.node
              (.leaf 6538 0x29510c7bc838662c6)
              (.leaf 6539 (packHex 0 [
                0x8000000000001ec70826e035,
                0x44cd5c38fa7187d08ea060ad23810003e7875151bc774b24])))
            (.node
              (.leaf 6540 (packHex 0 [
                0xc00000000000000345745479d8,
                0xd97b4eb6540ab0034158c080052530f39d11989c2680006,
                0xc8304000de36f03cfe4bb77380830004a80233a5fbcec8e2]))
              (.leaf 6541 0x100025ba4d9e1e4d8f446)))
          (.node
            (.node
              (.leaf 6542 0x215a4cece0daeaddc)
              (.leaf 6543 (packHex 0 [
                0x180000000000,
                0x18de1345fb1b9d0f3689c9dec44851103bd641c28000000,
                0x61473add0a3ac1d2abbf1812e00547818200bbfb,
                0x78b620f955eac80003b9880c0057d5638f084bc585100002,
                0xa03060051cb950007d12d8d1408600029bfdc12ec11473d8])))
            (.node
              (.leaf 6544 0x7a4b2bc689a4a98c4)
              (.leaf 6545 (packHex 0 [
                0x42818a757997f9d64248c02580069,
                0x5450200051270ad50e871408c10200041e136cfb04155f2e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6546 0x5a25b25ee44300b7a)
              (.leaf 6547 0xa2c2f8394bb734488))
            (.node
              (.leaf 6548 0x10023824511a37b942c76)
              (.leaf 6549 (packHex 0 [
                0x600000,
                0x5655753c1ab1586c5c990d597184210021af188060,
                0x2cd37042d550d62f00001f8186000b8fde40dee53994de]))))
          (.node
            (.node
              (.leaf 6550 0x29becad11f30d5336)
              (.leaf 6551 0x8a87f1e6fdf9fa498))
            (.node
              (.leaf 6552 (packHex 0 [
                0xc00000000001d57,
                0x23221ddaf2216819febab63e05d3877cf990140000000000,
                0x9dce31d0b9b857e9099e5ac12e8086358c1041eb6b7c4,
                0xccf5d152f9803d0009650a0c02485d3e92fcfcf0cf500005,
                0x4030600144977f54fe5a7b37c1060006f89bfb0b3d721b1a]))
              (.leaf 6553 0x243f4d4fb1b645540))))
        (.node
          (.node
            (.node
              (.leaf 6554 (packHex 0 [
                0x100000000000007700d6d3640,
                0xa06636672ba58740804050e8a38200030b71809cbe51f112]))
              (.leaf 6555 (packHex 0 [
                0xa0000000000001,
                0xe8c4b0b100a774e45a0364e1a81c58107e10e12600ad2732,
                0x13f9770c2280548010230a0c00c556d2a96619536dc80007,
                0xe4406003187258f7defa0e5101050003d3b08189662618a8])))
            (.node
              (.leaf 6556 (packHex 0 [
                0x40,
                0x2e3777f8b42dce86a740011f420300032fdf41055d1cecba]))
              (.leaf 6557 (packHex 0 [
                0x240000000000000c76bc47011d7,
                0xa3ed2ad3f5411a8077e78c180127d782363cf4299248000b,
                0xd840c002cff94e052702bf42808b002c3394b72176980754]))))
          (.node
            (.node
              (.leaf 6558 (packHex 0 [
                0xa0000000000023a9dec82e4c6b8a60,
                0xdcb6f4e2b838b83460490100000000000000012f95e6604e,
                0x65aef99b0fc0938028ac8c0c0201795df86ec5375a40000f,
                0xc84040005672330ae9aa80b4c1050003bf70bbeef6cc9a74]))
              (.leaf 6559 (packHex 0 [
                0x140000,
                0x1b9088659a81f712a0cb835564748aa40cdeae2020,
                0x3b5fd99347588daa5965f08198008bb0181,
                0x808e0721a5d0b50e33390002f608080029ea4913f7c098bb,
                0x902060019b035d46d928038dc085000609facca1fcbc47c2])))
            (.node
              (.leaf 6560 (packHex 0 [
                0x2400000000000bea3a6d86b3,
                0xd2768118d6f67c5c07b1077eff2040000000000000341168,
                0x210fde62422e3f2f6859058e02c00c387000000000000000,
                0xb0e61fe9880b10e675d150202008126306088ea026f86544,
                0xe10f0400ba0017b0285027b7ed981c47188c34a00022c102,
                0x80078cd50bb21430f57800003306140080e29ea26ca7fba6,
                0x9820a0009310a1029f51af6a00890005e87f6291605db3c0]))
              (.leaf 6561 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6562 (packHex 0 [
                0x100000000000000,
                0x96dcc36cfcb61bfd6a19a8216416400b00a0e1815acc43d8,
                0x7a1e23fdeb002e8005ec0a1400a0e99fa6d53593d9280001,
                0x9830a001682b652771ca35ed0089001d92017a5b5186e0b0]))
              (.leaf 6563 (packHex 0 [
                0xa0000000000118bb83bd26841fed1a,
                0x56ab0863a45520670029010000000000000012698db6efce,
                0x4f0498730cc0cc0045dd8c0c057ff957709e69be96180017,
                0xb0404001d16810b027c43693c10500097bec03e81f7eb9cc])))
            (.node
              (.leaf 6564 (packHex 0 [
                0xa0000000000073aeb3236cd0a24591,
                0x998fd262b838c0346879010000000000000001b6479b569c,
                0x7d8f9ed315c0938028b10c0c012658fd2c7dd3a71658000f,
                0xcc406002777e7272737be261c105000273d7fbf1cadf4a56]))
              (.leaf 6565 (packHex 0 [
                0xc0,
                0x1adb8d0e7f16e7e0700005ec20b004a89bb7b773b988324]))))
          (.node
            (.node
              (.leaf 6566 (packHex 0 [
                0x1000000000000001f798bc,
                0xa4a8d1ee5313a910314010772301000346ae67c53692ad76]))
              (.leaf 6567 (packHex 0 [
                0xa0000000000001,
                0xbe796f19eb939173ecf4c661a81c60108330e119c334f9d4,
                0x442b1e9d7980548010270a0c0006887d6ea1ce541fb00007,
                0xe44060000b62a38ca493dfdb410500039de5bd4a5fa042a4])))
            (.node
              (.leaf 6568 0x100143aa40a8b05300874)
              (.leaf 6569 0xb1bee24162b033036))))
        (.node
          (.node
            (.node
              (.leaf 6570 (packHex 0 [
                0xc0000000000040c,
                0xa8d248396e521734a7a09e3e45d587815d10140000000000,
                0x5124302bde4610e684546fc12e8086748c10b90a77e9a,
                0x703a5fea9e803d0009688a0c00ea87b3bb66a651f6180005,
                0x4430600212d1a358ed5b4fd8c10600065770f93ecbc1fd9a]))
              (.leaf 6571 (packHex 0 [
                0x80000000000d9962ef41556a,
                0x8fd1b30885879211ccc2aa036401003757db7d7e0e75bade])))
            (.node
              (.leaf 6572 (packHex 0 [
                0x800000000000001ef76c12331593d963d3ea60830034e,
                0x3c6040070dda3486ca55531fc1050004a06139d8e9df8dd6]))
              (.leaf 6573 (packHex 0 [
                0x600000,
                0x1b238e53a4a0eff911fa7b5ab184210c21c96c8060,
                0x1a6789dd995ec7afbc0001f81860014d4f0632952d6a0ba]))))
          (.node
            (.node
              (.leaf 6574 (packHex 0 [
                0x57f4de9a0f0923a9b9afc02e80097,
                0x502000481b2ab02dbd3c15c1020003e4c98faf6903a67e]))
              (.leaf 6575 (packHex 0 [
                0x1000000000000000695ab0,
                0xb5a5842e985833102fe00fb1e301000649bb8f604718ffcc])))
            (.node
              (.leaf 6576 (packHex 0 [
                0x200000,
                0x397b95f6b5563916de89ce48b17e2048207d848020,
                0x47734d7915a50a0c0001ee18200039fddba18ec0a24ea]))
              (.leaf 6577 0xad1c0fdd6be458a48)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6578 (packHex 0 [
                0xc0000000000000068e9aee6fb8,
                0xb6d473c3b7c0f3005d2c0c080009c1f0b1233009ce80000a,
                0x4040007fe368b39e90afab408300033a141a3b1b9967aa]))
              (.leaf 6579 (packHex 0 [
                0x180000000000,
                0x4d5c8d5787c1a23da5881522c44851503c1c71c28000000,
                0x9d36be1255e6122556ae7812f0054c718200552f,
                0x248f443b5b1ce0003bc880c005730c13fd3757bb1480002,
                0xa03060023f2984f07ba32f4bc0860002a7bd80f6835a7584])))
            (.node
              (.leaf 6580 (packHex 0 [
                0x105a53,
                0xd7bf8f0dc31407400ba00180a28100021fa7b441d5bbfa26]))
              (.leaf 6581 0x10008d6765d51902f7b30)))
          (.node
            (.node
              (.leaf 6582 0x3367ef70f3a91a6b2)
              (.leaf 6583 0x287b013266f6ac056))
            (.node
              (.leaf 6584 (packHex 0 [
                0x800000000002c3750f05be23a8ad9f,
                0xf61bed63f05f107bcc4100c000000000000001a1edb584d3,
                0x412854198fc08a0024630c080014830163a1dd821d400005,
                0x583040000344051b1f1feab3c0840003b08f1859bca370ee]))
              (.leaf 6585 (packHex 0 [
                0x1277ad,
                0x6ca09b7f1ec211a00d6001df2281000387b8ce93eeed4cee])))))
        (.node
          (.node
            (.node
              (.leaf 6586 0x1000be3821f2f840b89a6)
              (.leaf 6587 (packHex 0 [
                0x12a99a,
                0xa08645ed321b31c013c00397a2810030578df4143e1580e8])))
            (.node
              (.leaf 6588 (packHex 0 [
                0xe00000000002a10bb171dd7433279346983be40c6310849,
                0x490180000000000000565921860f0ad86be506ba4308320,
                0x1abf11c2f0ec9172e1d69ad40e4900ca002b2c142002afd,
                0xa44e2a1d89f2ad00022d0810006b44ba197ecc6ae2880001,
                0xc0308000f242fa078e7ef5ccc0870006ad133b694969bdf2]))
              (.leaf 6589 0x6928b8dade920dd5a)))
          (.node
            (.node
              (.leaf 6590 (packHex 0 [
                0x10000000000000001a68aa,
                0x79b0d1c53f63c09026800ae6a30100028f0fa0c212c07526]))
              (.leaf 6591 0x4fc998bbc13dae81a))
            (.node
              (.leaf 6592 (packHex 0 [
                0x20,
                0x4405fc1b1521e7c18c00055620100056ad7fb73bd01a3cc]))
              (.leaf 6593 (packHex 0 [
                0x80000000000000fa2897d833,
                0x8bd7e55ce3418600624033ed238100047331d21b1a858276])))))))

/-- Kernel-checked Algorithm 1 certificate for `6530 ≤ b ≤ 6593`. -/
theorem certChunk_102_ok : ∃ node : CertNode, verifyNode node 6530 6593 = true :=
  ⟨certChunk_102, by decide⟩

private def certChunk_103 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6594 (packHex 0 [
                0x80000000000008,
                0x94fcfce8ecb70d98e4284de1f0238017f920e0cc8c24c9e8,
                0xf84abf734c8042000a9f0a080148a67e88307c1c4a480002,
                0x58304000da47138412d689134084000583891cedc0962d34]))
              (.leaf 6595 0x2c55d34fd0b66ff6a))
            (.node
              (.leaf 6596 (packHex 0 [
                0x20000000000000043c8aed,
                0x3003410f41cd95038001466a3020003d2ab4c6084a7bc82]))
              (.leaf 6597 (packHex 0 [
                0xc00,
                0x35743c700f91dde14ac924608dc03c3f86080,
                0x620baad9dba641f9dc0000a8187002c891659b6724e1d22]))))
          (.node
            (.node
              (.leaf 6598 (packHex 0 [
                0x4000000000000000c9a734d7a5252d20d014e03a800dc,
                0xf86020011fd7b0a025fb7b1a810200024c0f839fc4249ee8]))
              (.leaf 6599 (packHex 0 [
                0x8000000000010d808cc10dae,
                0x90881debe6af8cd11d6132e8240100031401a65217ec05b0])))
            (.node
              (.leaf 6600 (packHex 0 [
                0x140000,
                0x1708d163d1017a67767c626f8c8b8db2139a022020,
                0x460b546e52d969a6a371e381f400c38c181,
                0x8079d5a55b9a40cb46c30003cf080800053bb805a8e94d51,
                0xb82040004e174f4f2ca1e0c480850004f532b7829bed8a5a]))
              (.leaf 6601 (packHex 0 [
                0x20,
                0xe96fc1580f791a2cc0002f618100021d1158a4b25ef57a])))))
        (.node
          (.node
            (.node
              (.leaf 6602 0x100737662576a07881bbc)
              (.leaf 6603 (packHex 0 [
                0x200000,
                0x21642f7fa45b37afe751364d718220c4214da48020,
                0x7330b34ac9f8d0f2c0001f418200030ce1789740cf4558])))
            (.node
              (.leaf 6604 (packHex 0 [
                0x100000000000000515c843,
                0x98e5a9ef7398523042a01b3203010003662c33d5a42e844e]))
              (.leaf 6605 (packHex 0 [
                0x180000000000257f757230ac8,
                0xf48bc72920cd8bf101e1032e040300044247d75d362577c6]))))
          (.node
            (.node
              (.leaf 6606 (packHex 0 [
                0x168857,
                0xf46807a18f058c4015e00442c281001b1f4d0835c4c296ec]))
              (.leaf 6607 0x708574ddcc949955e))
            (.node
              (.leaf 6608 (packHex 0 [
                0xc00000000000000ad82a931e89,
                0xb90458f4a9c0a98033208c08015a5c2975db121d27a00006,
                0xb43040000888b73a881e99da4083000679ff54eca93f92aa]))
              (.leaf 6609 0x230d10b8b2365df24)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6610 0x102a47a2b1824425c19ee)
              (.leaf 6611 (packHex 0 [
                0x1a6f9e,
                0x1b8528511810bb80108002a902810004a9ff96196bdc85b6])))
            (.node
              (.leaf 6612 (packHex 0 [
                0x200000,
                0x7629cdc30c00fc9333983c3910c13b40e438c7020,
                0xd05d4ff47d1c78494000148182002c191b4fb9ea0b991e]))
              (.leaf 6613 0x2000250c4694acc0306ca)))
          (.node
            (.node
              (.leaf 6614 0x38610119650a47d42)
              (.leaf 6615 (packHex 0 [
                0x1000000000021d09bc4842bea069830cf22ad64ec81,
                0xc8cff0d901c0000000000014d3fd753c197b3260d033eac4,
                0x104b4034d2e1c30000000000000010214f4cc073c816e3e7,
                0x4a815d006b5a182821861a7d89d42db5bc30065000da2142,
                0x540963050f1f9db2650000dd8610001bc996bf69e8c974,
                0x902080002a71f7bbb99e28eac0880012b0a5d74be5f9d598])))
            (.node
              (.leaf 6616 (packHex 0 [
                0x80000000000008,
                0x5c4e1ef59ad2c24c151d6ae18018900cff48e0c1514eec54,
                0xcde04c4b2d80320006b58a0800c46ad7b16a0a3f55d00001,
                0xb8304000f1b833589744e1f88084000bb5e39ba27579c94e]))
              (.leaf 6617 0x10007a285ba6294aa78a8))))
        (.node
          (.node
            (.node
              (.leaf 6618 (packHex 0 [
                0x20,
                0x64432b84be8420ef8000036c181000ad8aac109d497fd2a]))
              (.leaf 6619 0x6a7d996c0bf7d3f82))
            (.node
              (.leaf 6620 (packHex 0 [
                0x6000000000000025e240a7f355ea0,
                0x4c3dabbe14813c00906b0e080206d9f654124cc9e698000d,
                0x644040008dce1b83d1b4d1ea00830002d59f092955da4ae8]))
              (.leaf 6621 0x10005d4202460dbe9e4a0)))
          (.node
            (.node
              (.leaf 6622 (packHex 0 [
                0x8000000000138e78ea52402774a9f4,
                0x955bf5e4f88380d49c5900c0000000000000036562130dfc,
                0xeeac245dc6c0b00036930c08004ad30e9bce4e14a4880007,
                0x304000ea0aac887c2842604084008b85bd59aaea5dab72]))
              (.leaf 6623 (packHex 0 [
                0xa00000000000f4f56afcf61dfbb856,
                0xffc25562c43a00365be101000000000000000a29ec738ef6,
                0xa931fdcedac0960029e30c0c01b85cfac5db86530f180010,
                0x204060018eb496589fe87a54c1050003ddc369a6a36aa408])))
            (.node
              (.leaf 6624 (packHex 0 [
                0x80000000000001,
                0x97c9ee7bde913dadbbc07661fc24681906e8e0c6783281cc,
                0x879d2d45b70043000af78a080046d3876efb055580e00002,
                0x643040000186f7df8cf4108340840003166cc752084c74ce]))
              (.leaf 6625 0x1000a4673bae1d12878e2))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6626 (packHex 0 [
                0xc000000000000037b863e31cc6500,
                0x2e88fc6e14c14280954e0e1000b255e019b062dc4ca8000d,
                0xb04080026eb13142e1b387174087000a2affe8e5ceeb2726]))
              (.leaf 6627 (packHex 0 [
                0x1029c6,
                0x5dfde3ef834daea00b00015de2810005693bd74697ab8fbe])))
            (.node
              (.leaf 6628 0x10009c851f586a5b8a57c)
              (.leaf 6629 (packHex 0 [
                0x20,
                0x32c202b04d175970840004f820100068430a2a4bba8da2a]))))
          (.node
            (.node
              (.leaf 6630 (packHex 0 [
                0x80000000000005,
                0xd449afe1de4d6c44be45cbe1d82130156c58e0c49ab70a2c,
                0x59bea44e41803e8009c28a08000c56b41c61b4ead0a80002,
                0x383040001cd525266fe6ff9700840005cca555b188eddfec]))
              (.leaf 6631 (packHex 0 [
                0x8000000000000d,
                0x58f9511e5f323bc735f508e2682fd0276458e0cbb103268f,
                0x4bde3748818052800f690a08002c4db0642f319a87f00003,
                0x304000d40542b307c004c600840002c3a2a64e5d6bbe36])))
            (.node
              (.leaf 6632 (packHex 0 [
                0x400000,
                0x188e0fa0e809c0b00791508091621d141b4cf08040,
                0x11794e3ae0b25a53880001c61840003d954a71f14d70146]))
              (.leaf 6633 (packHex 0 [
                0x400,
                0x1514c52c9db767def70ada609d00478646020,
                0x194ec02da87abafa00000b61820007516ff11c14e9f920])))))
        (.node
          (.node
            (.node
              (.leaf 6634 0xc5371aeb727f2960e)
              (.leaf 6635 (packHex 0 [
                0x20,
                0x2b0fe81a63cfcd65c0004c2201000550efe803389565ba])))
            (.node
              (.leaf 6636 (packHex 0 [
                0x60000000000005b8654a8d51eaf9a,
                0xe075b26e1d820d8150db8e08019c9f768bec9f4475680017,
                0x904020004500c8357f8d1e480083000319c1efccbdbad7be]))
              (.leaf 6637 0x3001ab85f386345baa6f2)))
          (.node
            (.node
              (.leaf 6638 0x10847e151500f4dcb2)
              (.leaf 6639 (packHex 0 [
                0x60000000000009cc15785fa938d87,
                0xa40af362642f8026f1f8e080a127fc70401e64533680023,
                0x804020013c9fafef0b89889341030009889fef3e2d0e025e])))
            (.node
              (.leaf 6640 (packHex 0 [
                0x1a2aa3,
                0x5ee26f0088e0b201b80063ba281000516ae17f1fd9d479c]))
              (.leaf 6641 0x10003ff245b5478b901b2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6642 (packHex 0 [
                0x20000000000009f85a7301c4174568e225ffac6,
                0x3088108dbaf20380000000000001b6a7720e286d779bbb88,
                0xf985605580292fa386000000000000000a5a419e55431e8b,
                0xbe7b1b01ae005fbe2850073bc4848aee3ab4c1a0006f4102,
                0x8032cc558500df61aead0000810610000b764e8fb4543396,
                0xa82080005210692b4fe0ceb1c0880010e3a23d36a593a5c2]))
              (.leaf 6643 (packHex 0 [
                0x200000,
                0x8d6a6d18bb7f86e93f00e8d611e42d0c3899048020,
                0x3056567081ce3b62400028e182000218bc4091dd9c53ca])))
            (.node
              (.leaf 6644 (packHex 0 [
                0x8000000000001517528e75ea,
                0xf6f80f420f6389d0c420a446c381000251f1c1ace55ad430]))
              (.leaf 6645 (packHex 0 [
                0x18000000000f9115871ae7385,
                0xf64201c5f10a9101a7a250bcc40300053dadd8da311c17ea]))))
          (.node
            (.node
              (.leaf 6646 0x31551a1bc06285f44)
              (.leaf 6647 (packHex 0 [
                0x100000000000000010dcb5,
                0x8cab8db435f114f01b800637e2810007f0af06dde783e42a])))
            (.node
              (.leaf 6648 (packHex 0 [
                0x40000000000000011a211999cfbf31e731d9205ac01cb,
                0x4460200175ef2f6dbdda386181020006d066730d0aa1478a]))
              (.leaf 6649 0x10002ea4f88e26d7da2a0))))
        (.node
          (.node
            (.node
              (.leaf 6650 (packHex 0 [
                0x6000000000000680dce4e94b7c1ed,
                0xdc120f3620825a01a6ac0e08072dc5fdef338f9e4628001b,
                0x684020019137faf80e67ae1640830003136db1a90b1f41ee]))
              (.leaf 6651 0x22b7ae8438457cdea))
            (.node
              (.leaf 6652 0x25ba0df8a428e042ae)
              (.leaf 6653 (packHex 0 [
                0x20000000000000001e8096,
                0xd07e4f21d9c81cf01dc00720a3020004459426242c3137b8]))))
          (.node
            (.node
              (.leaf 6654 0x26b578ccb0f64271a)
              (.leaf 6655 0x2c654237f023991b6))
            (.node
              (.leaf 6656 (packHex 0 [
                0x200000000000000067576f,
                0x3ce270cb2bb5f6702a600cc8230200030db64c289e4aee26]))
              (.leaf 6657 (packHex 0 [
                0x1727a5,
                0x181ab6191a95f4601860051a4281005865f8027533526db0])))))))

/-- Kernel-checked Algorithm 1 certificate for `6594 ≤ b ≤ 6657`. -/
theorem certChunk_103_ok : ∃ node : CertNode, verifyNode node 6594 6657 = true :=
  ⟨certChunk_103, by decide⟩

private def certChunk_104 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6658 0xc5df3d073abcd78ce)
              (.leaf 6659 0x250ad1ca2c332e924))
            (.node
              (.leaf 6660 (packHex 0 [
                0x4000000000000007f1bc029f0abb9ca67d2ba08640371,
                0x2060200163f79158420d7fb841020009627f8f75a4649812]))
              (.leaf 6661 0x2dc7bbe8059d0d2c6)))
          (.node
            (.node
              (.leaf 6662 (packHex 0 [
                0x10000000000000004c0604,
                0xfd79d907e868a1301e400753830100026f1c0312030c7496]))
              (.leaf 6663 (packHex 0 [
                0x20,
                0x19018d0f2cbe2e8bb30000ee22010002e9bdc3889e2f103c])))
            (.node
              (.leaf 6664 (packHex 0 [
                0xa0000000000002,
                0x40467cbf1f127ae273352b61cc1fb813e028e12020b7878f,
                0x14e02f3468805c8012b98a0c0050ef52b5fc5d3f34280008,
                0xd0406001c6a9f723d5bc9c0bc105000336e26b4bce38c420]))
              (.leaf 6665 (packHex 0 [
                0x10000000000000011338db,
                0xffca0df37d885702f200f420301000218950b03a06c74dc])))))
        (.node
          (.node
            (.node
              (.leaf 6666 (packHex 0 [
                0x4000000000000000b41e42f327351bee6d596031000a5,
                0x5020000f36b43da5981fdc81020004951983518bedaabe]))
              (.leaf 6667 (packHex 0 [
                0x800000000000c9c1455f619b,
                0x14fed646926e8a90d9c0c37ce38100042cf1ea74f03bcd74])))
            (.node
              (.leaf 6668 0x100151d5064ac16e27ae6)
              (.leaf 6669 (packHex 0 [
                0xc4fb7edde14c87dc64ab80260006c,
                0x1450a00501588e442ae97583c1080005b60f03ca24eec39e]))))
          (.node
            (.node
              (.leaf 6670 (packHex 0 [
                0x80000000000001,
                0xf2ea1405c8e34abe6e128561f82400188e28e0e02293d04b,
                0xfc920130dc8042800acf0a08004ff801ec01bb102f480002,
                0x6030400090520f752b79053840840002e0f50c7cee1135a6]))
              (.leaf 6671 (packHex 0 [
                0x140000,
                0xf550d2dfa4a58b3a21e1ddfdec8d0de3140f2f2020,
                0x13814ac15358e55b259aa781f900c71f181,
                0x822f3f36639a63fb12c20003dc08080033a7222212fd5246,
                0xd0204000824a1155c553f72cc0850003e31988c963a6c83a])))
            (.node
              (.leaf 6672 (packHex 0 [
                0x40000000000000049b4f786ae33c85e6a3eda06580229,
                0xf4602000917e4cc68d37dedc41020011c4c211ce69cc8e8e]))
              (.leaf 6673 0x220fa29ed0a082ff10e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6674 (packHex 0 [
                0x4000000000000000616591fbc582f5933c85e02c4008b,
                0x1c50200146b50caf2219989f81020002141b0243f1b6101e]))
              (.leaf 6675 (packHex 0 [
                0x20,
                0xa1bff0a1e066f6370000452201000b034ebc7bf92eae6e])))
            (.node
              (.leaf 6676 0x215c411e39ad46dca)
              (.leaf 6677 (packHex 0 [
                0x8000000000004c7647a8b50d4158f3,
                0x3a3e2e234c4a68524db900c0000000000000012f089cece6,
                0xa92d9e6db8c073001ac60c080031060abae5afca7bf00004,
                0x583040008d7270925862ad20408400050ba8e093724b8a3e]))))
          (.node
            (.node
              (.leaf 6678 (packHex 0 [
                0x200000,
                0x55dbed35649719d0dc60f10a409f80495607020,
                0x1e5af9ad4352a459f80000ba182000d7ac9f9c9a9268f1e]))
              (.leaf 6679 0xa33900a588cf0d3de))
            (.node
              (.leaf 6680 (packHex 0 [
                0x4000000000000004e34a89991c0cc6e36bfee06c40267,
                0xd8602001210c544da51d7870c10200023a900c910f5dc776]))
              (.leaf 6681 (packHex 0 [
                0x47ab6218cf6af4e28c8f4026c006f,
                0x7450200049f77ddeffa4e228810200085e10ff618dc0b266])))))
        (.node
          (.node
            (.node
              (.leaf 6682 (packHex 0 [
                0x28cdad,
                0xfc3ef7938ca537a01860051ae282000397b0cad1cce14f2a]))
              (.leaf 6683 (packHex 0 [
                0x1c00000000000eeb575215786e9d7d9fa1865c5,
                0x707140686c220300000000000000834f0a478ac8a54a2c43,
                0xaf81ef00c07b182a23f1413d98cdf1df905008700162c142,
                0x1db53a08fc9f5582e240001468810008e8be9b8b67b1974,
                0x58208001d7c4a3f64eb39f0d408700029d24bd5f7d1d72ee])))
            (.node
              (.leaf 6684 (packHex 0 [
                0x252446,
                0xc6909ab7a5a1a2e01520040582820004f2e72e5f3fa53c84]))
              (.leaf 6685 (packHex 0 [
                0x600000,
                0x91b33b9dd1676e4bb0bcc0e713a18a814ba907060,
                0x2cd210ca3d88de1a4c00018a18600026e406f929184f1b0]))))
          (.node
            (.node
              (.leaf 6686 (packHex 0 [
                0x100000000000000045681d,
                0x6cf055776514987028e00c1223010007e6d1b31a3812947a]))
              (.leaf 6687 (packHex 0 [
                0x20,
                0x1f96d386389fcb95be4000b682010002520d58b0fd03f998])))
            (.node
              (.leaf 6688 (packHex 0 [
                0x80000000000016,
                0x6a4da0578f93247c6f4d60e2642f6026cf28e0e1df1dba31,
                0xb2f35be5f50052000f3c0a0800470eb8aeff98e8c5180002,
                0xfc304000efb0dbc3f71e8819c08400035a35fb3c723944ca]))
              (.leaf 6689 0x68dafddb46a667e46))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6690 (packHex 0 [
                0x3000000000001ae405543e43365ea3d86,
                0x6de918c21e4233b24804092156e501008c528714018c0034,
                0xb4502002911edbfa5cf4421081030006f556ce19e3a09ee0]))
              (.leaf 6691 0x5ecc9b90e0a8f8d12))
            (.node
              (.leaf 6692 (packHex 0 [
                0x20,
                0x21fa6b0ddc9dffede940010aa20100082cd600ce331280f2]))
              (.leaf 6693 (packHex 0 [
                0x18000000000003e46ddc41294,
                0x8fe9ab05226e8a00c960abc443830003171b7c7e9bfc1136]))))
          (.node
            (.node
              (.leaf 6694 0x72c5c09c4db8d5a58)
              (.leaf 6695 (packHex 0 [
                0xc00000000000000a520f0fefd9,
                0x4f8186e1fdc0c70042f58c080066fe6a9de23ab3ebf80008,
                0x44040003edf1430d6ad8f6f40830006ecf94f40c736753e])))
            (.node
              (.leaf 6696 (packHex 0 [
                0x20,
                0xe3bd955feb6b5ca270000d7e2010005190895c27644828a]))
              (.leaf 6697 0x3b7d72f5d165089ea))))
        (.node
          (.node
            (.node
              (.leaf 6698 (packHex 0 [
                0x400000,
                0x5c9a14c366efa9a453c9610d12a16ec125cfc7040,
                0x25ec0bd64e6ace887800017418400168cfbc0ea6905231a]))
              (.leaf 6699 (packHex 0 [
                0x3000000000001f26d73918511a8f81500,
                0xbadd1701ea81dcd1880414add38d68c7febfce0c0170002f,
                0x205020013df49f34260e2693410300151ffdb610cc15b636])))
            (.node
              (.leaf 6700 0x1000b90c4873a7fd2c68c)
              (.leaf 6701 0x100038a6e97ff96be6856)))
          (.node
            (.node
              (.leaf 6702 (packHex 0 [
                0x20,
                0x22956df770969de1b580009182010002530b39f2785ecb2a]))
              (.leaf 6703 0x98d1db1031532c416))
            (.node
              (.leaf 6704 (packHex 0 [
                0x80000000000000397796f06a,
                0x28759d341cf185305080254ca38100026b60a5d35287569a]))
              (.leaf 6705 (packHex 0 [
                0x400000000000000037ece431c837b7525ecbe02f8009c,
                0x450200132021690adeabdd60102000441ee286d7aa0679e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6706 (packHex 0 [
                0x1000000000000001550444,
                0xbd19441cffd15d303980154c23010002ed8a0a65835666a4]))
              (.leaf 6707 (packHex 0 [
                0xc0000000000000858a8794c718,
                0xa3cd9c6973c12d8085850c080053f319b6dd5cd75d30000c,
                0xb44020000cf4a8b64842dd6ec0830002dd8c5f545904335c])))
            (.node
              (.leaf 6708 (packHex 0 [
                0x80000000000011,
                0x78acce225a3c393944712862682ff8279eb8e0e4f7546588,
                0x8c2349de8b8052800f788a08002232c64143d12f98780003,
                0x43040008382d170ade4a89c408400035e31fa9cf9a1caac]))
              (.leaf 6709 0x1001152acfe3f0f60be82)))
          (.node
            (.node
              (.leaf 6710 (packHex 0 [
                0xc000000000000039b25097df72,
                0x26a9d1abd3c11c8079330c0800700e5d9169ca3dfb08000b,
                0xe84040001dcf1f5e8e3f0acc40830002a080817209a20dfe]))
              (.leaf 6711 0xf85da89bbd0ed7b7a))
            (.node
              (.leaf 6712 (packHex 0 [
                0x80000000000018bae8a0f998,
                0x28b0ffc253f8970bac097716381000395c1a845722c835a]))
              (.leaf 6713 0x3ec7a4b12e06b7500))))
        (.node
          (.node
            (.node
              (.leaf 6714 0xa70f2cd6530fb300e)
              (.leaf 6715 (packHex 0 [
                0x1000000000000000972e5d,
                0xa095562c6f609b7027200b3123010002bdfce30914b53146])))
            (.node
              (.leaf 6716 (packHex 0 [
                0x60000000000174856c7f2ae2509107d8b,
                0xc5d323037284f51a4808c201d1412c322177e9400224005a,
                0x845060015d4a27398a30fe9a4106001227dac8cba9393e0a]))
              (.leaf 6717 0x1000248ea3c7c4db932f8)))
          (.node
            (.node
              (.leaf 6718 0x3cd3b3a3cf26addb7a)
              (.leaf 6719 0x30b270f7d779cd436))
            (.node
              (.leaf 6720 (packHex 0 [
                0x14000000000001410e35da0cb4e2138,
                0xe4958de2402b8021a3b0e2000000000000000095d954982f,
                0xf746f1ea64c077001c848c1800b9115c5e51f3e25660000c,
                0x1440c00767ae24645585904d410b0008f11351395dfd425c]))
              (.leaf 6721 0x2e34c67902d10cfa2))))))

/-- Kernel-checked Algorithm 1 certificate for `6658 ≤ b ≤ 6721`. -/
theorem certChunk_104_ok : ∃ node : CertNode, verifyNode node 6658 6721 = true :=
  ⟨certChunk_104, by decide⟩

private def certChunk_105 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6722 (packHex 0 [
                0x140000,
                0x623ae576b53ceb6ac89b652a54760ae00d5a3c2020,
                0x2501310c381737980f63d981a0008fbf181,
                0x80d243ea26a4c1005bc9000305880c00c0d4c24f05fb0639,
                0xd8204000a417030e89b8f5da4085001c6b0a6626a5dce3ce]))
              (.leaf 6723 (packHex 0 [
                0x24000000000015210ecee521,
                0x1157885b3865645d87d807bed52040000000000000282081,
                0x10b55d8cd3bbd946185a05a802d480387000000000000000,
                0x406ff726407d878da38cf020a00845c3061742455e74c73b,
                0x3ffd5600bc00182e2850055d816ad94331d9366000235102,
                0x8008afc775ead2af35d90000338614000c3e07ba5b470bc4,
                0xf820a0009cfb41422cd3ff4e4089001ef1455e21bdc53b16])))
            (.node
              (.leaf 6724 0)
              (.leaf 6725 (packHex 0 [
                0x100000000000000,
                0x901214f270c94b832ac6dbe16816a00b5270e1828997569d,
                0xad1fbcc817002f00060b8a140148ce8c27830e0d7d380001,
                0x9c30a0002711417acb77254a408900027c265356e7fdfafe]))))
          (.node
            (.node
              (.leaf 6726 (packHex 0 [
                0xa00000000001c480ea8f24c3da7eaa,
                0x56a8c3e3b057086adcb9010000000000000014bab3ca1c90,
                0x7cc417f14ec0d00047e50c0c013ddd493154839993e80018,
                0x2c40400316ab0028fb38a744c105000313321e7b6692b7f6]))
              (.leaf 6727 (packHex 0 [
                0x80000000000000ecd0c760f8,
                0x6613c91ffb8e864068c039c643810009e1efaf0d054ac5e4])))
            (.node
              (.leaf 6728 (packHex 0 [
                0x14000000000000663815fa6f4fe9bcf,
                0x642db662402b8021aa88e20000000000000004f1927a65b4,
                0xed03f15c14c077001c890c1801a7dfe8c13592abe2f8000c,
                0x1840c00504f6bd811d20e7bd410b00026f68c4fba8fc5b1e]))
              (.leaf 6729 0x11be9eb68cd6dbc5c8))))
        (.node
          (.node
            (.node
              (.leaf 6730 0x1000b9b2f36ce0801535a)
              (.leaf 6731 (packHex 0 [
                0x80000000000557cc3849080c,
                0xf9c3a55a82718ff18361feb20401006ff255234033437f4a])))
            (.node
              (.leaf 6732 (packHex 0 [
                0x6,
                0xe9e2a35be6ed917ac8f86e41b23037384f79f,
                0x80800000000000000028f9a3e345bcd42f0ed060224005a,
                0x9c50600381aa915bfab04ad9c1060006bbcbbbe60b802f70]))
              (.leaf 6733 0x1000b4cc66075a71a70ce)))
          (.node
            (.node
              (.leaf 6734 (packHex 0 [
                0x4000000000000009ea0ccb8dfd73a153daeee07cc030b,
                0x94602000ed5d6e936da3070941020011b08710c36f1b5284]))
              (.leaf 6735 (packHex 0 [
                0x1026c7,
                0x2dcba852f801b7200a60013ca281000233a7b502c8477ef2])))
            (.node
              (.leaf 6736 0x2874e58b10e227640)
              (.leaf 6737 0x28449338345ef7324)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6738 (packHex 0 [
                0x13c58a,
                0x5d3e5e05365770200de00200828100069f69400326cb9f7e]))
              (.leaf 6739 0x4c857185dc220def2))
            (.node
              (.leaf 6740 (packHex 0 [
                0x400000,
                0x5a7636f5baf542c55379f9a9136180c13e3847040,
                0x469bf5cdc73c8ace000018218400023f407305f047fc5c]))
              (.leaf 6741 0x2000303e9b8c3449e3650)))
          (.node
            (.node
              (.leaf 6742 0x4afe4c4e6bd513992)
              (.leaf 6743 (packHex 0 [
                0x1c1ebc,
                0xf2d4125d400ea30015e004484281000269ec2362facb7d7c])))
            (.node
              (.leaf 6744 (packHex 0 [
                0x20,
                0x23af3072b3e45ba640003b62010002625d65775b1cb784]))
              (.leaf 6745 (packHex 0 [
                0x1124aa,
                0x7d5512d1a55fd66010a002b1c281000bdb17947802b70dc2])))))
        (.node
          (.node
            (.node
              (.leaf 6746 0x1000337cedbf049ba7f54)
              (.leaf 6747 (packHex 0 [
                0x4000000000000000371c3f84b596fe61422c203e800f7,
                0xb4602001fe560785b309440ac10200059c7b2840b4253b50])))
            (.node
              (.leaf 6748 0x10004db5cb20ae8532fa2)
              (.leaf 6749 (packHex 0 [
                0x40,
                0x8e5b4cadcd32568c80004ac2030002fafa2f779de8692e]))))
          (.node
            (.node
              (.leaf 6750 (packHex 0 [
                0x8000000000004dbcd68afe0f,
                0x3732caeaaf5d8c7111c11e70e40100094340048685cb1466]))
              (.leaf 6751 (packHex 0 [
                0x20,
                0x246edda0f7cf042b80003e62010016545101040a4f5e26])))
            (.node
              (.leaf 6752 (packHex 0 [
                0x2497b6,
                0x985ae7bddc90932012a00344c283000f87f7c885785dbc78]))
              (.leaf 6753 0x4b878682efbe58afa))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6754 0x43aea139811e7cd592)
              (.leaf 6755 (packHex 0 [
                0x40000000000000004b20c6eac98ee024f2ed2038800d0,
                0x48502000e1ad7df0c1e00ec9c102000379207f71f9ea0946])))
            (.node
              (.leaf 6756 0x2d74886d393980f04)
              (.leaf 6757 (packHex 0 [
                0x6000000000000000db8b70,
                0xc3df2ea79a6516102360097c2308006178c77d4cd80ffbba]))))
          (.node
            (.node
              (.leaf 6758 (packHex 0 [
                0x400000000000002966c588148c2096f91402608a8039f,
                0x2c60200151b7053df1b6e08f0102000e6f82dafa8e6da6f2]))
              (.leaf 6759 0x2ca484a3858097d10))
            (.node
              (.leaf 6760 (packHex 0 [
                0x80000000000006,
                0xdd054c2736e8d262f142621c27f01d2fc8e0d04299a182,
                0xe1c67c1b2b0048000c4c0a0800899f0645b7d2d4dad80002,
                0x943040001422255e932824ed4084000623115587027002c4]))
              (.leaf 6761 0x2c51b09279396d97c))))
        (.node
          (.node
            (.node
              (.leaf 6762 (packHex 0 [
                0x400000000000000187fb6bab457b66d43014e04a40148,
                0x1460200021c694806d2ff958c1020003998b1e4141325700]))
              (.leaf 6763 0x7fdf14b480ae00410a))
            (.node
              (.leaf 6764 0x100031848706802d9ff84)
              (.leaf 6765 (packHex 0 [
                0x1c0000000000063c2f50bd6084a8caab9886245,
                0x78721069b42203000000000000007f46635e0b84e2b45dbb,
                0xff81f200c2721828c5df3d69a9ce245a714008800165b142,
                0x96548f0ef4034501100014888100042315e519a76d226,
                0x282080003b765662dd4b1d3c8087000298b5f12bad3b3766]))))
          (.node
            (.node
              (.leaf 6766 (packHex 0 [
                0x102546,
                0x75cc8f4862236c600c8001ac8281000c3524ca727f8073b2]))
              (.leaf 6767 (packHex 0 [
                0x200000,
                0x22f7297acc018e6efa809730a80a4404d0287020,
                0x6e415da6d0fd3b9140000be1820003cc428e1ed8c5eddc])))
            (.node
              (.leaf 6768 (packHex 0 [
                0xa000000000003e6d582386403ec1bb,
                0x97b1faa2d03b9838d4a901000000000000000550f855e4d5,
                0x621adfdceb4099802b5f8c0c006a5cb61fa7c4d556e00010,
                0x8c4060054a03c02d0b5ed9f90105019a84297f852331a9a6]))
              (.leaf 6769 0x59e4a45587dca4a4a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6770 (packHex 0 [
                0x87a67e667617f11d37fc402840076,
                0x68506009ff69b4d8f260a2d2c10500049c68dad7b2d8b852]))
              (.leaf 6771 (packHex 0 [
                0xc0000000000000168aac07fc05,
                0x2a68ee8664c0fc8063520c080040e91e5d9fb2d9c2b8000a,
                0x6c404000c07623589c2d6962408300119ea675b8537b4fe2])))
            (.node
              (.leaf 6772 0x1000e7585eab2b02e08b6)
              (.leaf 6773 (packHex 0 [
                0x60,
                0x1fd5263739d5691a64000436205000397bf62678960f03c]))))
          (.node
            (.node
              (.leaf 6774 (packHex 0 [
                0x3000000000003dabfb269de868009e835,
                0x627f18420e42185588040ba7d35c485736a9f89c01840032,
                0xf0502001e01ae6dd7005c8434103000372e082da441ffb80]))
              (.leaf 6775 0x6ddc8540ae6b6aefc))
            (.node
              (.leaf 6776 (packHex 0 [
                0x54deeba19f61a440d50bc02e40096,
                0x1c502001a628cfd9f3de8e33810200066f133d6c2af09baa]))
              (.leaf 6777 0x2569c0c280d15d436))))
        (.node
          (.node
            (.node
              (.leaf 6778 0x10006e121840709b20926)
              (.leaf 6779 (packHex 0 [
                0x80000000000079d2c673eea7cef595,
                0x78bc7c63584bd054e90900c0000000000000007579033ffe,
                0x356863e07b4074801b640c08001b13ba573faaadf2d80004,
                0x683040007fd2be215d706115c084000707c642cb794bfc74])))
            (.node
              (.leaf 6780 (packHex 0 [
                0x40,
                0xa6d2fd3636f8932b40005a62030006cbd9c6dd75ae552e]))
              (.leaf 6781 0x2814c86a56993e39c)))
          (.node
            (.node
              (.leaf 6782 (packHex 0 [
                0x3000000000004a714f1f4655f4a660851,
                0xf4631641d341b7f1480406ac8f4eced9f886c10c0164002c,
                0xa4502000f88687ac750d2fcc81030002e9813efdad3c074e]))
              (.leaf 6783 (packHex 0 [
                0xa00000000000090067e4cfbb215830,
                0x284ca1622c29881f2470e1000000000000000094d2a76b2d,
                0xe5003bf8f64073001acd8a0c000d37edeb03e9700e00000b,
                0x8840600c4793e7aa4df8aef84105000bbeb742424f65f49e])))
            (.node
              (.leaf 6784 0x1000d8140fa2feb58f074)
              (.leaf 6785 (packHex 0 [
                0x800000000000024d403361be,
                0xc8bbf3d5ddd786806e203ed40381000a061400d25b4a6b2e])))))))

/-- Kernel-checked Algorithm 1 certificate for `6722 ≤ b ≤ 6785`. -/
theorem certChunk_105_ok : ∃ node : CertNode, verifyNode node 6722 6785 = true :=
  ⟨certChunk_105, by decide⟩

private def certChunk_106 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6786 (packHex 0 [
                0x200000,
                0x28652442fc039fc707083bf0e40fd009e3547020,
                0x84b2d5e413acf031000011018200021573d4cf5c91b358]))
              (.leaf 6787 (packHex 0 [
                0x10000000000000007a7059,
                0x70517f04412cdf502b600d55830100029f01b2d3e19e0684])))
            (.node
              (.leaf 6788 (packHex 0 [
                0x1000000000004866572e7707b,
                0x4a4dc2558358f416c01cc58240200054e609c7ca5957b5a]))
              (.leaf 6789 (packHex 0 [
                0x1800000000000baabb93a6af3,
                0x56fdfac4c01b8b70f300eac2e40300090736574282985296]))))
          (.node
            (.node
              (.leaf 6790 (packHex 0 [
                0x1000000000000000d3b1c8,
                0xda25f56d20b9f1902e000ea6a30100031a9fd1eb6a367e32]))
              (.leaf 6791 (packHex 0 [
                0x1575be,
                0x1f9f646c7c86a9601700049ec281000729b3b0438812011c])))
            (.node
              (.leaf 6792 (packHex 0 [
                0x200000,
                0x17081b66963e6d123f66359af17e20302052988020,
                0x35651c5aedebba1cc0001ec182000c0cfba8f41df0ab92]))
              (.leaf 6793 0x28a0ff2f08095aad0))))
        (.node
          (.node
            (.node
              (.leaf 6794 (packHex 0 [
                0x10000000000000069d9401,
                0xabce2a3f9025003039201515830100021f2c7901c0a01122]))
              (.leaf 6795 (packHex 0 [
                0x30000000000072e9ffc10ba542507fb1f,
                0xc01d1a6252028ff84804209a593718b617b0ac1c01a4003a,
                0x40502000dd4bbc89871e4b6181030002d7d2c1bc72cf81e4])))
            (.node
              (.leaf 6796 0x24276cf56de27217e)
              (.leaf 6797 (packHex 0 [
                0xc00000000000005478d2f50e1e,
                0xc2d70503fbc0cd8046970c08001fecc8eb9443f5f2500008,
                0x4c404000874a4104315e998f80830005e5864580748731e4]))))
          (.node
            (.node
              (.leaf 6798 (packHex 0 [
                0x6000000000024342da,
                0xc18e8d740ca9f4db37322635e04c43a480a0000000000000,
                0x808aaa04e004b149e3f925215815500a3f40e107bf2ddd48,
                0xc5a09905a18043800b038a0c0183c21c9d621690dac80005,
                0xe8306034738fe600c33bed0481060002c6cd0db56c82d08e]))
              (.leaf 6799 0x47ec84485f68f4c0a))
            (.node
              (.leaf 6800 (packHex 0 [
                0xc00000000000000719a646abad,
                0xf7264800dec0c28040750c0800df68af95a718d6c2300007,
                0xd0404005f887cd0bcb965ff2c083000495188ccccbde74c2]))
              (.leaf 6801 0x2d2268f9da969ccce)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6802 0x3f297ed458e622e34)
              (.leaf 6803 0x89b18530835f2c9f4))
            (.node
              (.leaf 6804 (packHex 0 [
                0x60000000000001347417fab8f43b8,
                0x256c2f7e1c01e8812a858e0800d50b15e1bda9381ef00015,
                0xb44020001b7bb92dcef47868c0830006be58f06e07e7e2f0]))
              (.leaf 6805 (packHex 0 [
                0x20000000,
                0x26682c95919a324407ee01182630110dd1818219d1,
                0x31af0731d6b2440004e2880800f2766311c20a8c9ea80001,
                0x643040008208b5f3fe091a8d8084000a4e9bc645eab59b98]))))
          (.node
            (.node
              (.leaf 6806 (packHex 0 [
                0x2000000000000faacc0ca6f4b00d2f662b54746,
                0x488a6091d2420380000000000000ffd86eea242f8c15074e,
                0xb5857056c02a3403860000000000000005ffcfe75a4ee54e,
                0xd0abbf01b20061b6285008f5705043aaa6687ec000711102,
                0x800ea49fc934732bce8c0000828610004bcc34aec7fd8137,
                0xf0208002a0925a2e748a61ae40880002717d393818654904]))
              (.leaf 6807 (packHex 0 [
                0x80000000000001,
                0x4e33058ebf42a1bb8eabc821ac1cb810da30e0c9e3eca50b,
                0xcacd7b0b0e80380008248a08003ee93132543116e0180001,
                0xf43040009b58a4a1b44eb357c0840002593f348c07e2e5f6])))
            (.node
              (.leaf 6808 (packHex 0 [
                0x10000000000000001a455c,
                0x6b4cc70e7a681e3016200455e281000bea3c9a59333f4d2e]))
              (.leaf 6809 (packHex 0 [
                0xa0000000000043592ff7b9763f802c,
                0x2cdeb322f840004003690100000000000000033af7f7a8a9,
                0xa3940840fdc0a2802fb20c0c019bc097bbec85f302a80011,
                0xc44060014c1901f386d2c01bc1050004376cc266e3f6cd9c])))))
        (.node
          (.node
            (.node
              (.leaf 6810 (packHex 0 [
                0xa000000000000cf476bc101a8699ce,
                0xc3fbbc62602ef0262da0e10000000000000000785a315e37,
                0xacc068e52a407e801f8b0c0c005ea1972a8e9be7ed48000d,
                0x8406000ad555bd8bd0e8d11410500024b9ab64978dadc40]))
              (.leaf 6811 0x28082e178a572f324))
            (.node
              (.leaf 6812 (packHex 0 [
                0x30000000000013ebf7fb9d15e7eff8a6c,
                0xc2071621d001b2a1080406d482adbfe390746ed40164002c,
                0x44502001a1dae8e8cb8a1928810300b09e64f83c77056f9e]))
              (.leaf 6813 (packHex 0 [
                0x20,
                0x3267623d0b826f79ca000118e2010002d563ed76d3ec0f4a]))))
          (.node
            (.node
              (.leaf 6814 0x48de5ce7841c15d9e)
              (.leaf 6815 (packHex 0 [
                0x400000000000000043f0cdfca56ee74d401aa036000c1,
                0x28502000c6e10acbb2323124c1020006b0b44b846a4f8bb4])))
            (.node
              (.leaf 6816 (packHex 0 [
                0x800000000002686c34d6079af11f13,
                0xde3c80e42466488bd42100c0000000000000010f0a3ce8df,
                0x841c6bec1040918027cf0c08003132e8bf8197cf6d480005,
                0xa83040008eb67fa9a06d94ba8084002cf171012c0349be9e]))
              (.leaf 6817 0x10002d76257ba82854304))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6818 (packHex 0 [
                0x600000000000003971a297fa5e1ed,
                0xd37ef41e14c1430095d80e08012cf253f0bfa17ae9b8000d,
                0xb4404001937021ebed84c9c20083000921a877873996a8ba]))
              (.leaf 6819 (packHex 0 [
                0x4000000000000015aeaa6a4dc0a74a7b53e5a06d40272,
                0x6c6020001ac0d8be9bab54c9c10200032b7c2775453327a4])))
            (.node
              (.leaf 6820 (packHex 0 [
                0xc000000000001d1,
                0x1c5076b31594ca4ebfe59a2c83a78370ee90140000000000,
                0x2538f3afc6a7a1e0be1e4c0cc8046210c10193ed37e3,
                0xaf056fe4da002c8005950a0c0060fe234282bafa7cd80003,
                0x8c3060009b2f78c79806a87f81060002504a8eaa081df29a]))
              (.leaf 6821 (packHex 0 [
                0x103c78,
                0x88c9d99868c43fe00ca001b50281000298aede0d84a52596]))))
          (.node
            (.node
              (.leaf 6822 (packHex 0 [
                0x200000,
                0x8646e7d432c5e93c599e410bc0bec062db87020,
                0x16ed0b74c9bccd36000000d6182000425ded60f66f7d56e]))
              (.leaf 6823 0x2ec6dc39a95716d8a))
            (.node
              (.leaf 6824 (packHex 0 [
                0x100000000000001de478c6cd2,
                0x6f1fb455560d8620656036b743820002d2e66a9d3f08443a]))
              (.leaf 6825 (packHex 0 [
                0x200000,
                0x1e9ed287312afeb9e6fe777311014280ed0487020,
                0x339dd999bfec7aa43400014c1820004044b5b038348f07e])))))
        (.node
          (.node
            (.node
              (.leaf 6826 0xb509ed7c22dabb37e)
              (.leaf 6827 (packHex 0 [
                0x80000000000798c44c54f050,
                0x83baa8209ed590f1a4e24a82640100880f714b84c8fa9056])))
            (.node
              (.leaf 6828 (packHex 0 [
                0x40,
                0x3e6b3f559054b12da14000a4e203000a912c26eac5a02662]))
              (.leaf 6829 0x7214a15a57622415c)))
          (.node
            (.node
              (.leaf 6830 (packHex 0 [
                0x200000,
                0x14ee32da354f66a1d1eba8ef31701eb01ddc608020,
                0x356f22b239f2367340001d8182001f8d8af1e18d477f1e]))
              (.leaf 6831 (packHex 0 [
                0x200000,
                0x4ed9f7bd78684f0a74460490d60e700882107020,
                0x4b0708cdb4433a78380000fc1820002e3b2ae8c2c88c674])))
            (.node
              (.leaf 6832 (packHex 0 [
                0x140000,
                0x193c5b74d24c42771dfe2bd1ed4820c6b10a6082020,
                0x256ba9003f9820911fd09b81ce00ab67181,
                0x807a3c3008fc807604570003720808006a9f03cdb142886c,
                0x9820400041d31b884611432340850016ac1c3b95e9227086]))
              (.leaf 6833 0x367574f7f9f6f7db6)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6834 (packHex 0 [
                0x800000000000fb8b87289edfba2268,
                0x6b019f635c4c4055b6e900c000000000000000aeadf6d655,
                0xf955774a14075001b930c08000138c4266ede0e5d380004,
                0x6c304000899be50a8a3f97c840840010bbb99385ce73b916]))
              (.leaf 6835 (packHex 0 [
                0x200000,
                0x10197fb05441ba647f8c9710518220a8211e308020,
                0xc503d2bc6bef3a4580001f2182000b38b32b80864ba59a])))
            (.node
              (.leaf 6836 0x100142f78486e70e04546)
              (.leaf 6837 (packHex 0 [
                0x305252,
                0xae804fa001b94c400ba001818284000ea6c18072f9132ae2]))))
          (.node
            (.node
              (.leaf 6838 0x8877f35055af24efe)
              (.leaf 6839 (packHex 0 [
                0x4000000000000000b8cef2cf64846c9283ee20628020d,
                0xa46020011d102e9fcbaeb188c1020004ec5513a0b145960c])))
            (.node
              (.leaf 6840 (packHex 0 [
                0x8000000000002f,
                0xab8ee4eaf459c1e813614e30c42b0448d2100f436d72065,
                0x4078da86e780698017518a0800010b50baa4fb2617180003,
                0xf43040003a09dc1f1d5e7bfac0840004d286155d0d36b8e0]))
              (.leaf 6841 0x280dec93ec9a2a0be))))
        (.node
          (.node
            (.node
              (.leaf 6842 (packHex 0 [
                0x200000,
                0x83db0fa2961a6be585b4c6f311e157c1079dc7020,
                0x360f971456f6db2e4800016018200045c2b9ff344ddbd46]))
              (.leaf 6843 (packHex 0 [
                0x200000,
                0x2971a94f3eb849d2a79a16b3b1b827582d2d808020,
                0x6ec52bf770a194bfc00024618200036a15fdbb09bfbbc8])))
            (.node
              (.leaf 6844 (packHex 0 [
                0x106a9f,
                0xe56f2542d41b1a600c4001a0a28100034bffabbe9d10a05e]))
              (.leaf 6845 0x50024935331b63c23fd42)))
          (.node
            (.node
              (.leaf 6846 (packHex 0 [
                0x20,
                0x85749631cd6e28e5c0005c82010002e0c8b9c1b55e7292]))
              (.leaf 6847 0x34fc80ff439d4edca))
            (.node
              (.leaf 6848 (packHex 0 [
                0x203942,
                0x46dff9b9cf8c3f800ae0015722830003fa5cacbea72d8d00]))
              (.leaf 6849 (packHex 0 [
                0x20,
                0xb8e0fcc9b9b2f1c4000010c62010002ddc5650e3991c686])))))))

/-- Kernel-checked Algorithm 1 certificate for `6786 ≤ b ≤ 6849`. -/
theorem certChunk_106_ok : ∃ node : CertNode, verifyNode node 6786 6849 = true :=
  ⟨certChunk_106, by decide⟩

end Papers.arxiv_2406_06191
