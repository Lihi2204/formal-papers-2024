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
# Algorithm 1 Kernel-Checked Certificate Part 14 (`2690 ≤ b ≤ 2945`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`2690 ≤ b ≤ 2945`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_042 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2690 (packHex 0 [
                0x40,
                0x59585837e9aab4bf300005e420300030311feefa21503b2]))
              (.leaf 2691 (packHex 0 [
                0xe00000000000c27,
                0x28dc69515d1217145ce2f23b0569869f3a92180000000000,
                0x1369eb971377827ee7343d3c2d02d20168c51c28000000,
                0x117825f2cf54eb9d2f97580bc002663182001927,
                0x2ca683e48dfcc200020a8810004ae5b8f650f6259a680001,
                0xbc308000dd5b5dc7531a1097410700077b0536ecb62f0ec2])))
            (.node
              (.leaf 2692 0x10002e65176841e13f6dc)
              (.leaf 2693 0x500038eda8030a49f7ac0)))
          (.node
            (.node
              (.leaf 2694 (packHex 0 [
                0x102f55,
                0xf7e3e5d3784f96000b000159a28100027395d1de6e721720]))
              (.leaf 2695 (packHex 0 [
                0x200000,
                0x19e0ef63a9920629e010b62b0d40e2008337c8020,
                0x212528e4011e8e71ac00010c182005713acd81c1d2c2d5c])))
            (.node
              (.leaf 2696 (packHex 0 [
                0xc0000000000014c,
                0x5019500c9f28de4284f91a22428781dd1110140000000000,
                0x2b18e3e5a6e18e2935325c099002b2a0c1003c7aab4e,
                0x4eb70049d800240003e78a0c006211c2336394aa0a300002,
                0xd0306001a9ddc898231f5e150106005540cb68459ca43834]))
              (.leaf 2697 (packHex 0 [
                0x200000,
                0x8b6acf40ae6db651d6d3c89b16a1de01c8d4c8020,
                0x10647568667699d8e80001f4202008125fa14ae64f72200])))))
        (.node
          (.node
            (.node
              (.leaf 2698 (packHex 0 [
                0x100975,
                0xb63b770b6fb60ee0082000d22281009abfc3ba4183338796]))
              (.leaf 2699 0x2a9f4d7621eafd162))
            (.node
              (.leaf 2700 (packHex 0 [
                0xc00000000003cd3126,
                0xbd4e89e56adf48223d31f02e843bb5089140000000000000,
                0x3705f67282050ad9e86271e14013280892d0e20dbc968d4e,
                0xa4cf3546d5803f0009d90a1c00c63ef6f2e5a96cc2680005,
                0xa840e004bdd43324894553c0c10c0002446596899639c284]))
              (.leaf 2701 (packHex 0 [
                0x180000000000072e4b3e515b9,
                0xdb8cffb1cb438940b4608eeee403000320b72eef7a4488ca]))))
          (.node
            (.node
              (.leaf 2702 (packHex 0 [
                0x140000,
                0x14c705f85b62af6cb2a4c6b6c4184ca0367732020,
                0xaa735bc7cf36751afa7180db0031a7181,
                0x8012bd3eb90d12169ec700016a080c007b8186c6aec24405,
                0xc0206007b389df9fd2fe10bec08500094dd80856aa7b1ff8]))
              (.leaf 2703 (packHex 0 [
                0x140000000000,
                0x1f875f5d0ef1fab0b1750414523604ca8567ae9224000000,
                0x868f91441ed6fa6b35200d8c3783c9024c7c204000,
                0x1d952c38b25798a0bf00d183902fc00fa4838,
                0x785f6751c76eb26bf602c012e00353830600c5b7557423f3,
                0x543b900076000b5028500111333b211733834bc000134103,
                0x1a94fc8993fdc6d7a100002086180059152130eb85ca54,
                0xf820a000925541c98c00fec1808a0005a480543cfac226a6])))
            (.node
              (.leaf 2704 0)
              (.leaf 2705 (packHex 0 [
                0xa00000000001be1dcd,
                0x317664f72670f12f2c71b026582b42e89100000000000000,
                0x627fb88e78760a053827ee0e40bf003e980e18012c48a65,
                0x3651211ac5801d8002d48a180104d8e572d37ee287880001,
                0x430a00155b5af0e2d363040c08a0007fd50acfbcb5de212]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2706 (packHex 0 [
                0xa0000000000009ca23457caab4236c,
                0xd06d0de20c26581b427901000000000000000263e65c52a2,
                0xcd3f8540c5c06d8018d80c0c0036675a23f2d6e9e058000b,
                0x50406009058acc764a6e913541050004c8fd7018b30bb908]))
              (.leaf 2707 0x335824bfda76306a6))
            (.node
              (.leaf 2708 (packHex 0 [
                0xc000000000020db5ec,
                0xca5c40a0586dc5466ff1f02e943bdac49140000000000001,
                0xbda5f0d26cee8f61c136f321401328089728e2077f61f0fc,
                0xc0826036dc803f0009dd0a1c032753d649031f652e980005,
                0xa840e004ec57fa27b6f18f88410c00025ac8c894977eee8a]))
              (.leaf 2709 (packHex 0 [
                0x3032b7,
                0x8975a14aca8de2200ba0017ca2840003fffdb334543f9b54]))))
          (.node
            (.node
              (.leaf 2710 (packHex 0 [
                0x8000000000003f6833a58bf7,
                0x4aa132b328938950b5e090ef84010009543614c266b00df2]))
              (.leaf 2711 (packHex 0 [
                0x200000,
                0x4415298afc688b4555f03f09008580369307020,
                0xae7ef617d234aa4140000ac1820010e51b3fb10ef4ac24])))
            (.node
              (.leaf 2712 (packHex 0 [
                0xc000000000000a1,
                0xc4c545a7ce76b25523ae4e22428901df6d10140000000000,
                0x4cff780a7181ecb40f973c099802b560c1003bb62af2,
                0xb174db896880240003ea8a0c00679aee0265579744700002,
                0xd430800c5a30318e9585525041060003a358349540fdb256]))
              (.leaf 2713 (packHex 0 [
                0x100000000000069764e50d416,
                0x305167cf8d938c510e4118566402000316f5b0b764936dae])))))
        (.node
          (.node
            (.node
              (.leaf 2714 (packHex 0 [
                0x200000,
                0x6f9a920e8ae6784bc5e91109c09480413847020,
                0x19f1e7b47ac334e1500000bc1820002f21c9f9d88e7e04e]))
              (.leaf 2715 (packHex 0 [
                0x6000000000000006d71c4aefe5c7c,
                0xe3d0b7960ec0c98044558e0800f1c40bbd04c6daa2a80008,
                0x8c404000fc1353fa16c1f31900830007ceaf9076725ff26c])))
            (.node
              (.leaf 2716 (packHex 0 [
                0x1000000000017bfd592d75f24,
                0x38112d21bdb99251d6e2c320e482000a9f3be7da8c1a3702]))
              (.leaf 2717 (packHex 0 [
                0xe00000000001be74589717bfc0d9cfc80689a3b457186af,
                0x9b9218000000000000043133893c972756da5dcb6c2d02d6,
                0x16bac1c2ddac1346581c7a70759d00bd0026a21820025b1,
                0xa5f6311bd04b9100020d080c0006a1f7371246f341f80001,
                0xbc30800387f230ddda7354d3010700048fa29f52b0f9e396]))))
          (.node
            (.node
              (.leaf 2718 (packHex 0 [
                0x11f1ef,
                0xfb67d6fe9e92ee4010c002bba2810002ffaa6b7e602960fa]))
              (.leaf 2719 0x3e5137d7c5ea6be20))
            (.node
              (.leaf 2720 (packHex 0 [
                0xc00000000000001053dfe9c8047e7,
                0xdacd2c0612c11b0078268e10005b782a80ea12cf8060000c,
                0x744060000004d8b06387fe7d00870004c38cdce54cbd507e]))
              (.leaf 2721 0x183f0c2b39cebd27a6))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2722 (packHex 0 [
                0x100000000000000065cf3f,
                0x39fd60ce974aecb025800a716301000384093a0a2fc4c2e6]))
              (.leaf 2723 (packHex 0 [
                0x80000000000b1e709c953a3aa37d06,
                0xc3c26464947580b03fa920c0000000000000016a215bc343,
                0x3ca3710bfb40a58031338c080029700b3134952d30a80006,
                0xdc40400054eee1a3b7a7bdc4c084000646538863aa06a6d8])))
            (.node
              (.leaf 2724 (packHex 0 [
                0x1085f3,
                0xdcd76ea843217e00d2001d0e28100059d9488404e5dd76e]))
              (.leaf 2725 (packHex 0 [
                0x60000000000000001166ca,
                0xd98a521e66f53b3016800473230800036a0df3dc41a3d474]))))
          (.node
            (.node
              (.leaf 2726 (packHex 0 [
                0xa0000000000059e,
                0x3d016aa3466f56c42066c230c42904458c10100000000000,
                0x4fbde724ca90c0982e4acc0aa8033d18c0c08bd9fbef,
                0x1f87509686001b0002748a08002c34c3aea5b2db84480000,
                0xec3040008c7659c66efc506a40850002d4b59b00e41e377e]))
              (.leaf 2727 (packHex 0 [
                0x20,
                0x97dd65e702a076a540005462010004baca05f64bcd9e1c])))
            (.node
              (.leaf 2728 (packHex 0 [
                0x300000000000058dcd54f9a5f5c89893b,
                0x3da513417d0138f408040a51cb1e848b0280663401400025,
                0x6850401a81fce796412fead181030006650021f910ce18a6]))
              (.leaf 2729 0x396f1cc84d2f57ed4))))
        (.node
          (.node
            (.node
              (.leaf 2730 (packHex 0 [
                0x1,
                0x1b9304036fb76799dee39ff9be4646ea89f78,
                0xb121c00000000000028931ed4bb361cd98a5af19c3b04230,
                0x2aa822030000000000000001c8b6bdc1fb94880290e9813c,
                0x5b4818287cdd5037dabe4f51fe4005e000c3514200367b,
                0xc7a4800c9d7ec30000d08810005cd11d375ab81427480000,
                0xdc30800be7593e786d856022808800044e2930c590f1b458]))
              (.leaf 2731 0x2f235ed49092c0ee0))
            (.node
              (.leaf 2732 (packHex 0 [
                0x1000000000000005d9f632138,
                0x87eeb1a14d7f84d049401fd123820002f18dc8c0666cb7de]))
              (.leaf 2733 0x200034db56bb018e25fd6)))
          (.node
            (.node
              (.leaf 2734 0x300832ce27fe6057e)
              (.leaf 2735 (packHex 0 [
                0x300000000000013e7a45dedb382a775de,
                0x73c70fa11f40c38d8804004bc030096957bce14c0108001b,
                0x58502000539ab19908570da3c10300187277843ba86cd21a])))
            (.node
              (.leaf 2736 (packHex 0 [
                0x800000000000f781ce00265c8a2510,
                0x1fc61623784f805be71120c0000000000000008e6199f8d4,
                0xedd46299c2c07b801e2f0c08006fe4cad9c84f6d69580004,
                0xf440400076f5d2fd9eca6948c0840002a82362435b3e17a6]))
              (.leaf 2737 (packHex 0 [
                0x100000000000000015da46,
                0x1cfdee409e50cb7017e004eb830100071b3ff6c09f0ee876]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2738 (packHex 0 [
                0x2aad31,
                0x31bec5a57cdc5e2016e0049ac30200024c96a10d51d48412]))
              (.leaf 2739 (packHex 0 [
                0x8000000000000b,
                0x3819ddcf35792381a9d9f5a22028301d7f3900c476db8ab8,
                0x275c2a3d9a004a000cde8c080095f5e114fb0ca8abc80002,
                0xcc304000978a5a7add2f98980084000290003298750c4eda])))
            (.node
              (.leaf 2740 (packHex 0 [
                0x100000000000001937e80bb12,
                0xfebe74e50d2d853050e0259923820002a6a200ada542e854]))
              (.leaf 2741 0x20009c9d70baa78692c00)))
          (.node
            (.node
              (.leaf 2742 (packHex 0 [
                0x6000000000000002c40e9692d1295,
                0xee3a94ee0dc0b60039bc0e08000c688708d95c982a480007,
                0xa04040004b839bfd6eba6617408300038f0e9e4df302f2e4]))
              (.leaf 2743 (packHex 0 [
                0x1033f3,
                0xe388724f7eafbea010c002bb22810007d5534d77a7c5a558])))
            (.node
              (.leaf 2744 (packHex 0 [
                0x200000,
                0x3355480ebdc44206d245415c371fe30403f745c9020,
                0x7912d3a49b632dff80002e8202000307192700fbd106e8]))
              (.leaf 2745 (packHex 0 [
                0x300000000000006cf1f87054549d7ac8b,
                0xe79f0ce0db807ccfc80400da587ba5e38d6e0f5000dc0014,
                0x44504001c300c027262a556f410300157a2f9302bb9fd09e])))))
        (.node
          (.node
            (.node
              (.leaf 2746 0x4e87d3a62b196013e)
              (.leaf 2747 (packHex 0 [
                0x300000000000016ac727419da0cd535f7,
                0xd1cf10212980cf29c804008e43cc2f5a3dc0d9140110001c,
                0x68502001cbc07b8124e4c16fc1030020f4334225e6a8bfc2])))
            (.node
              (.leaf 2748 (packHex 0 [
                0x600000000000001019be0ea50b747,
                0x577fd2661040e80056488e08003aadc64ca64dbbb7180009,
                0xf8404001771ee896801f0ee0c083000b9558527ef4d7642a]))
              (.leaf 2749 0x100023c53be8ea85999e4)))
          (.node
            (.node
              (.leaf 2750 (packHex 0 [
                0x200000,
                0x21f1ebdfccb515f5d043ab076063c0218807020,
                0x3b18248cd70cbba2c0000861820002e3626c6fba09b8a6]))
              (.leaf 2751 (packHex 0 [
                0x600000000000297d38,
                0x72be54885a20606b8eb18e224423e28c80a0000000000000,
                0x272460dce5ad3a413729c6e1080ed8059b30e108b8f19772,
                0xe68299da7180330007018a0c0078023834641d2d0b380004,
                0x6040600438dab2bc7e0c7bc1810600020ebe317217b3770a])))
            (.node
              (.leaf 2752 (packHex 0 [
                0x2000000000000000533adf,
                0xa0449ed1a0602270218008ac43020003040541011659525c]))
              (.leaf 2753 0x10004104bad02ad31f530))))))

/-- Kernel-checked Algorithm 1 certificate for `2690 ≤ b ≤ 2753`. -/
theorem certChunk_042_ok : ∃ node : CertNode, verifyNode node 2690 2753 = true :=
  ⟨certChunk_042, by decide⟩

private def certChunk_043 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2754 (packHex 0 [
                0x60000000000000097db56b028eb1b,
                0xef29096e1080ed0059698e08004f87245bf180c26fe8000a,
                0x384040033a194fdca2ea27e4c0830002796267d3174da0e2]))
              (.leaf 2755 (packHex 0 [
                0x140000000000,
                0xd98f751ef138fd11169cd4f745d07cc07ab542020000000,
                0x655e51b59dce0adf071b18144005f081818021e8,
                0xeb5035312900ea00024c880c0050ac3da2506f3182a80000,
                0xe43060009a18bd3cdd3aabbb008500031967433fe201aa44])))
            (.node
              (.leaf 2756 (packHex 0 [
                0x1200000000006db160a8cb7af1c,
                0xfdbe64768a64486b1896f2c9220000000000000c84968608,
                0x2ab963c9f6e435c3f8498032ca82038000000000000014dd,
                0xd93cbd4450b36e26a583b032601117038637a17b3fae8243,
                0x19ba60114002e00305000bbe0f26fb530ce00e0003de102,
                0x801c71b93e97714a7988000053061400489ae6e714f4ecd9,
                0x7020a00f9223f368525343a9c08900040646f7ede48e56a4]))
              (.leaf 2757 (packHex 0 [
                0x500000000001e23f1e,
                0xd5dbd85581d2b765d1f21a340047e8309080000000000000,
                0x8505d5e348b2debb98e4361100f4005ded8e0c04bc0d141,
                0x490a4509f680238003d58a08004c0e132b43621822a00001,
                0x4030400025b1c0622fbc1162c085000298ab39d15a027a52]))))
          (.node
            (.node
              (.leaf 2758 (packHex 0 [
                0x140000,
                0x21545efa234f7598351d28c44905920461672020,
                0x1d885294184581c9f133380f8003cb6181,
                0x800e1ac694385b1774bf0001a4880c001d19fa23fea61c18,
                0x202040000605c1afffb0e11a40850005fc736359741fc1fa]))
              (.leaf 2759 (packHex 0 [
                0x111928,
                0xfc65aa4e1f82ff6013200365630100089752ae48663b19c8])))
            (.node
              (.leaf 2760 (packHex 0 [
                0x600000000004e22eee,
                0x8c1ef29db22d1c374cf21433684686b490a0000000000000,
                0x2f486d01bb45218533504e215414d009d808e107a11462a6,
                0xc581967f710043000afd8c0c00a44f859e9eadcd49880006,
                0x20406010d388d78440392a044106001fe7827a1899017ae6]))
              (.leaf 2761 0x41217c489dc4f1f68))))
        (.node
          (.node
            (.node
              (.leaf 2762 (packHex 0 [
                0x100000000000c0ec7d78c4cb0,
                0x18108b4903b1905190c21c4c848200027369f0d1aa8ca8bc]))
              (.leaf 2763 (packHex 0 [
                0x200000,
                0x5ffd7768a940cd5754f54d080070802919c7020,
                0xf5e2534e18c7a6afc0000941820003b14ded8bb4a8c66e])))
            (.node
              (.leaf 2764 0x10010c2bfb573ab39237a)
              (.leaf 2765 (packHex 0 [
                0xc000000000000b2,
                0x6b00605804aea8268150be204253819f2590140000000000,
                0x10e3e54c83318035d4234408e80266a8c100a749ab00,
                0x8730ffb081802200038e0a0c009343469eaca9eb4be80002,
                0xa030600223669cab49bbca69410600020bfd93655a6ae6aa]))))
          (.node
            (.node
              (.leaf 2766 (packHex 0 [
                0x800000000000c683fc1dbb6f,
                0x5357c4211e898b90f740f1ad84010009391bddeb06f58c4e]))
              (.leaf 2767 0x8ce8bb71ac105d1c6))
            (.node
              (.leaf 2768 (packHex 0 [
                0x30000000000018eb231236b3da55823ad,
                0x69431a424f828b81c90405f0b427877e8f89774c01b0003c,
                0xf450200044f0dd2f29b7b48541030025cc94b27d5be79cb0]))
              (.leaf 2769 (packHex 0 [
                0x19bf66,
                0x5fa27c78aaea8c201a4005c683010007a70614d2e43660c6]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2770 (packHex 0 [
                0x10000000000000021d25aa775,
                0xef49eadb7cd484b045e01d758382000200a0011c5e0763de]))
              (.leaf 2771 (packHex 0 [
                0x200000,
                0x232b801aa079663a4684eb06e05c001d60c7020,
                0x203edf79058d26e2c00007e182000233823dab02f33d62])))
            (.node
              (.leaf 2772 (packHex 0 [
                0x6000000000000011d9e4b74a5dd45,
                0xf3df74c21381268080670e080037a6d19ce3d4cdf948000d,
                0x404000ce7aa4d6e63ae44e40830004da3fbe5042af4c1a]))
              (.leaf 2773 (packHex 0 [
                0x102cd0,
                0x9b5ff3816adbe3600b8001778281000db950b4b85673c078]))))
          (.node
            (.node
              (.leaf 2774 (packHex 0 [
                0x80000000000005edd77e936aaa6972,
                0x6d163a222428901defe900c000000000000000531e20a76f,
                0x2c384a3828c04a800d020c080022c41c6cc6b62a3b180002,
                0xd0304001cfe04cba85701a554084001658d57ba0e0672328]))
              (.leaf 2775 (packHex 0 [
                0x600000000000000657fbd57b5fd9d,
                0x143268b210c0ef005aae8e080087a3077166c2f57288000a,
                0x504040018ae78415deb67258c083001e5f8de9302c59a1e6])))
            (.node
              (.leaf 2776 0xbaf34a70fb020e8c4)
              (.leaf 2777 (packHex 0 [
                0x400000,
                0x4e2d182aca938b43a4097b0760640021c287040,
                0xf948c07be2df1dc1800008618500072a06a5d6c24ec74e])))))
        (.node
          (.node
            (.node
              (.leaf 2778 (packHex 0 [
                0x200000,
                0x983a5bbd6594ceb510eca1b0f611800bb49c8020,
                0x4e9e44f45e85ed1f800013e1820004180785615912c7a2]))
              (.leaf 2779 0x278d25b87f85f358e))
            (.node
              (.leaf 2780 (packHex 0 [
                0x80000000000023,
                0x69ef6edfc582a7f013b07c628833782c89e100ddb5e5fed6,
                0x7d7991425c80590011850c08002ade43d8af438cb9080003,
                0x703040008dad2f3c0f3eb6d8408400678c62e75c8c23f814]))
              (.leaf 2781 (packHex 0 [
                0x20,
                0x3a68ff815162ae360c0005402010002bd00c87ee71033fc]))))
          (.node
            (.node
              (.leaf 2782 (packHex 0 [
                0x200000,
                0x11f24777d525a44442fda79f0dc0ee408f2008020,
                0x3f2eaeb760b5319640001161820002584684f18295eeb8]))
              (.leaf 2783 (packHex 0 [
                0x200000,
                0x9efd17084ec86734fbdb5b08e08200344007020,
                0x1b06600499782f88a80000a81820007928fb58099505c40])))
            (.node
              (.leaf 2784 (packHex 0 [
                0x600000000003d673dab89ccc8bb5f962d,
                0x1fdf20e32844485c090833280b27f74b2b12a91802140056,
                0x385060005fc404a0e7e9a841c10600050aa69583f21633a6]))
              (.leaf 2785 0x1005f31d0650429f3de36))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2786 (packHex 0 [
                0x30000000000000c3d457a4d2f04960b77,
                0x697f1501ae817faf08040645d04ca8977c0b8624015c002a,
                0xd0502000ca984c8a5bf7b5ba0103000232c7470edb01e22e]))
              (.leaf 2787 (packHex 0 [
                0x102241,
                0xe09de744e31d96000a8001422281000a144b0f27bee5b276])))
            (.node
              (.leaf 2788 (packHex 0 [
                0x10000000000005523d8ecab149068ae,
                0x2e8244629834f02eaa4101800000000000000040c01ce9d5,
                0xc9f87de8eec05b0012248c1400a61f2fa98532d0c9880003,
                0x8430800059878fd7d1e503ac4088000271d1ce5baa35a016]))
              (.leaf 2789 0x30005b90b347ba17d9638)))
          (.node
            (.node
              (.leaf 2790 (packHex 0 [
                0x30000000000001590982122c1e9bf6119,
                0x98f10813500dce68804020d0cbcd7bef26b2efc0118001d,
                0xa0504002d866104f28c41aa6410300079c242f4844753114]))
              (.leaf 2791 0x748ea82267debb23a))
            (.node
              (.leaf 2792 (packHex 0 [
                0x400000,
                0x1251bc363f7696dbcda12b06e05b001cc6c7040,
                0x32ec865ffde49e7c6800007c185000478ab45529995c5da]))
              (.leaf 2793 (packHex 0 [
                0x58dfaa2e3321a393cdd20035400bd,
                0xdc602000f45436a579ac66d2c102001075f0c8e58a1d7064])))))
        (.node
          (.node
            (.node
              (.leaf 2794 0x431dc64a7d36988d2)
              (.leaf 2795 (packHex 0 [
                0x800000000002a08f3bab30ba51d5d6,
                0x6159232044d0483a5900c0000000000000006122dae043,
                0x46909031d1c06e80192c0c0800fd119c5fc0925ab1080004,
                0x60404001900f59086cb087b7c0840005c8e6cef7dbf72626])))
            (.node
              (.leaf 2796 (packHex 0 [
                0x205822,
                0xe6b03543df46a4200d0001c8a283003186ddae5a7183afd2]))
              (.leaf 2797 0x100021b3447cba43f0062)))
          (.node
            (.node
              (.leaf 2798 (packHex 0 [
                0x1f0c02,
                0x1e87eb9dc6e5fb201bc0064fc3010008deb45c176342af86]))
              (.leaf 2799 (packHex 0 [
                0x100000000000000021bc44,
                0xe1faaa8a1e891d701d0006cb43010005c090dc85b7c12e98])))
            (.node
              (.leaf 2800 (packHex 0 [
                0x49c4c973603b8d620f86c02b40086,
                0x406020011427805536b5d62c4102000271882ea55bf59880]))
              (.leaf 2801 0x602434878ad348a10)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2802 (packHex 0 [
                0x200000,
                0x8a17c929848f6479653283094088c038d047020,
                0x1492b25a7f95d48b4c0000b01820003dae1821ee988878c]))
              (.leaf 2803 0x927fdf34fe665b1d8))
            (.node
              (.leaf 2804 (packHex 0 [
                0x400000,
                0x32d596dbc214f0f2e5dce0f0b20b1c057d787040,
                0x1fedca40e5c794bc440000da184000634818ae3ffcab7b2]))
              (.leaf 2805 (packHex 0 [
                0x18000000000042619923ce0108b696c,
                0xb59f0324006108800f09224000000000000004bacb30419d,
                0xeab474947408f0026ac0c1c00c8602ce6b9fc9ed5480005,
                0xd440e009cc8e8ce1259d4848808c0002ebd7259c3839db52]))))
          (.node
            (.node
              (.leaf 2806 (packHex 0 [
                0x800000000007d987e4e37b27,
                0xaa3e126ab4e98ea15801a310c4810068289a472c5b673ede]))
              (.leaf 2807 (packHex 0 [
                0x140000,
                0x280fdb5de6a665f93b0e088bc4384f5039ab72020,
                0xf1990cba8ca73f88043d80e10033e9181,
                0x82967a0d9a38beccff65000175880c0044077ebdd05b7ebd,
                0x502060009039aadb8231bdcf408500029d60127b084cec72])))
            (.node
              (.leaf 2808 (packHex 0 [
                0x140000000000,
                0x169f3a219d1b1089778a04533a3744f585b9111224000000,
                0x73a1dc47d5a2e68271f256b43883e7026b27204000,
                0x5214ed09a5e11842f155f783a03120105a838,
                0x77718603de137d722f574013400374a3060046cb528fbc5e,
                0xfac5500078000bae286006314598f425e90492e00013b103,
                0x485cc891b5ca0a6ca100002106140041f3e065d232bf0a,
                0x4820c002c1bb5a8bd149f0abc08a0004b0efe74b6a4e184a]))
              (.leaf 2809 0))))
        (.node
          (.node
            (.node
              (.leaf 2810 (packHex 0 [
                0xa00000000000ff7c5e,
                0xb61b178a1755b715dcb1ba27ac2dce1c9100000000000000,
                0x46dc4f614793bdc2efaaece0e80c48041700e1807456add4,
                0xd6b35b645d801e0002eb8a1802413b15f3999c72df780001,
                0x830c000d8ef8d59ef0843a6c08a0003cd5afe4ee4e50266]))
              (.leaf 2811 (packHex 0 [
                0xa00000000000083db68d95f2c9c454,
                0x5f045ce21c27b01cdcb901000000000000000090741ea2f4,
                0x5a2cc202b5c0708019f90c0c00f0d92c9d5b1644b1e0000b,
                0xac406003f8f03a9af71c5ded0105000378cf245bd16f16e0])))
            (.node
              (.leaf 2812 (packHex 0 [
                0x20236d,
                0xbdfee3076973c8e009e00123628300023007a0aeeb412eda]))
              (.leaf 2813 (packHex 0 [
                0xc00000,
                0xe99ce102b9882a2136690008b2003094402e7890c0,
                0x25681bd8bad64dab000002ec20c0003bc18de0fc2edc47e]))))
          (.node
            (.node
              (.leaf 2814 (packHex 0 [
                0x4000000000000000bf686f12e6a0f949f3e7a04000101,
                0x44602001bed46a0e42e1190a410200026f78dc0ba3778996]))
              (.leaf 2815 (packHex 0 [
                0x800000000000017eb4b58c59,
                0x5b581419e98185104e6023a3238100039320fecd76377b2e])))
            (.node
              (.leaf 2816 (packHex 0 [
                0x400000,
                0x17f4e1ee8697dad1608025b6472123300459a449040,
                0x131f37e5136ec9fc1c00030a20400036bd9a505c841b5fe]))
              (.leaf 2817 (packHex 0 [
                0x8000000000000019ed0d8781,
                0x77029624907f847040e01a09438100021bdce087a52b4418])))))))

/-- Kernel-checked Algorithm 1 certificate for `2754 ≤ b ≤ 2817`. -/
theorem certChunk_043_ok : ∃ node : CertNode, verifyNode node 2754 2817 = true :=
  ⟨certChunk_043, by decide⟩

private def certChunk_044 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2818 (packHex 0 [
                0x8000000000004bbaf711323a,
                0x4f23de74cc58aa0dbc0c69ce4010010e9c6b2b9d6de80ea]))
              (.leaf 2819 0x2926f924f6df476e0))
            (.node
              (.leaf 2820 (packHex 0 [
                0x60000000000000389deda796d7793,
                0xe1f0886613011f007b3b8e0800e3f3e47fc262568cf0000c,
                0xa44020000aa75ad8bad5fab04083000298113b0161b641c0]))
              (.leaf 2821 0x2000260a683bba7c9a14a)))
          (.node
            (.node
              (.leaf 2822 (packHex 0 [
                0x80000000000000,
                0x477f3e832dd52b3094e5c2e1f4239818145100cf0284b333,
                0x8f080995cf0043800b0a0a080034186fe181b305d4780002,
                0x843040085e88d7a1c088ca9fc0840002073fde64c4155e86]))
              (.leaf 2823 (packHex 0 [
                0x200000,
                0x15fa84d420873f63bed27cad6f20a32004356bc9020,
                0x2c03d681eaac35aca80002fe20200049b0bc635c3e1786e])))
            (.node
              (.leaf 2824 (packHex 0 [
                0x8000000000001f,
                0xd07e258ade3a7c6cb146fd629434902e1d0100e410cebb11,
                0x46e3a34b0a005a8011f88c080015629324483d4c2d200003,
                0x8030400033b315bdae35e7f300840002984d4d7c22ab1392]))
              (.leaf 2825 (packHex 0 [
                0x10000000000001f7cfe3b92c2,
                0x865b8d721c089a0be609c68040200020df427e8f6ddfdaa])))))
        (.node
          (.node
            (.node
              (.leaf 2826 (packHex 0 [
                0x20,
                0x4348036bf1125926940008d62010003727e8e5ee8817f8e]))
              (.leaf 2827 (packHex 0 [
                0x8000000000000a,
                0x5c4760c9f4334165b633a861cc1fd814043900c7d52ce66c,
                0x5285c74e34803e00099c0a0800239f48fde834892f000002,
                0x4c304001f2b2b6a3a9a5b8c80084000ea01ef955a54b3eba])))
            (.node
              (.leaf 2828 (packHex 0 [
                0x80000000000000002f9ab81ab4d27006b1a82033c00b4,
                0x146060066181c1c67cf9a87ac1050003dd9a9582e0373726]))
              (.leaf 2829 (packHex 0 [
                0x800000000001e1ab92bc1ade878c24,
                0x8015b863a054e06676d120c00000000000000129eaba3f53,
                0x36ccc1801ac0818020b48c080044c0a462bd943584f00005,
                0x384040008efda33e8b7989bf808400021b525fe4eb7cf9e6]))))
          (.node
            (.node
              (.leaf 2830 0x77f695d53b9985c8a)
              (.leaf 2831 (packHex 0 [
                0x50000000000305b5c3,
                0xbb3859ae998f5c6d61721e34904930209080000000000000,
                0x1033b1a172b400d0e7dceda1100f6005f2e0e0c032dff7db,
                0xcfc871c8c580240003de0a0800181eabd408e3f3f1e80001,
                0x40304001a976951d85c09ffec085000517eeac4cd05c3754])))
            (.node
              (.leaf 2832 (packHex 0 [
                0x800000000000e87028e25f2a4e9e7d,
                0x37de64a39c544065402120c0000000000000011b557694d4,
                0x47cb40658bc0808020698c08005c87e4538454c2a8800005,
                0x30404000a9325adce8747e984084000d8f6ecedea3e339ce]))
              (.leaf 2833 0x276775427aa6e299e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2834 (packHex 0 [
                0x600000000001151622d50b684c7fd635a,
                0x559f15e1ca01a93bc80808d30f2c37201700ac90016c002d,
                0xcc506001bf27566e504ee645c106003e6158d3f755affd68]))
              (.leaf 2835 (packHex 0 [
                0x300000000000136ab73ab673faa1c757e,
                0xd86514a1a6417392c8040367100d04da4760e01801580029,
                0xdc50200678beec28258e41f00103000751d7dcdfca2e8f5c])))
            (.node
              (.leaf 2836 (packHex 0 [
                0x2000000000000000251cf2,
                0x66273b708520cd301de00723830200054b0809e3c094b7a6]))
              (.leaf 2837 (packHex 0 [
                0x243e67,
                0xf6ac166531005c2013a00391c302000271cf7fe4c7aa74d0]))))
          (.node
            (.node
              (.leaf 2838 (packHex 0 [
                0x600000000000003ad0ebd73740605,
                0x531e642616416680b23f0e08007e81d128d5e11ec0b80010,
                0x284020002805b0995c12d6c141030002b8efd2c7fa871d6a]))
              (.leaf 2839 0x2e360d99eadee229e))
            (.node
              (.leaf 2840 (packHex 0 [
                0x600000000002545abe,
                0xa95e7d8e49af9cd10671d82b5835105090a0000000000000,
                0x142b2400b7a0cc886a82b66134120807c288e102844aeb5e,
                0x5c119982aa803c0009140a0c00ba00698e717ec3a9780005,
                0x4c406000daa16b1354501cbac106000399cac8236912af06]))
              (.leaf 2841 0x71fe46547bebbb1d2))))
        (.node
          (.node
            (.node
              (.leaf 2842 (packHex 0 [
                0x10a596,
                0x9a78c4997e8c6d801000028b02810003f0d67102b41be35e]))
              (.leaf 2843 (packHex 0 [
                0x8000000000000a3c389c13e0,
                0x4aba2d9ba702881094c0679564010004202f11cd91fbc6b8])))
            (.node
              (.leaf 2844 (packHex 0 [
                0x100000000000000,
                0xfe9d17aced7166ab0b025ae17417b00c3ba0e1819a1df3b0,
                0x6445cfc8380318006a40a1402215fc737a595ce47080001,
                0xcc30a00213fa14d7be3539a44089000321c52259c09a4f70]))
              (.leaf 2845 (packHex 0 [
                0x80000000000000,
                0x32baff938e0ba8eac34ada614813d0091620e0c257c6f93a,
                0x5579fcbfeb802b8005500a080062570661d9369ab7a00001,
                0x8c304000b2f0738a1be0f45ac08400037c0d866f32c87a20]))))
          (.node
            (.node
              (.leaf 2846 0x5e202506ef59ea352)
              (.leaf 2847 (packHex 0 [
                0x6000000000000069b2bdd053dc524,
                0x28ff11ce17417800c0ff0e0800161336e91c1e4476c80011,
                0x8404002ea424951b65b6baec1030002669c289b1decce54])))
            (.node
              (.leaf 2848 (packHex 0 [
                0x600000000004a09925,
                0x7a0898a66688a1568f723c38b8531b4c90a0000000000000,
                0xd1f1ff22fe78a881ca4777216816900b46e0e109338ddbb1,
                0x9dcac38a128047800c3d8c0c0022f9ad07760f7d07e00006,
                0xa4406002fadbec3bf842340701060002b108ecc04794ce12]))
              (.leaf 2849 (packHex 0 [
                0x800000000000633678d7e84ed79e6f,
                0xfbfe7a634048e04f79b120c000000000000000ba80fd9c5f,
                0x2281b60fad4073801b060c08004d578ea49a3239a3b80004,
                0x984040016a72c53861d53c7c4084002575f2495ce1f47160])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2850 (packHex 0 [
                0x300000000000296f81eeff52a13f0e214,
                0x2bd91862138220f788040970c4341667d7bf5d0c01900036,
                0x850200122f67a58e952f44041030005fa5508bcbf8e8c00]))
              (.leaf 2851 0xb81bd4dfa6162588e))
            (.node
              (.leaf 2852 (packHex 0 [
                0x3000000000037f5d7792822014b89b695,
                0x34c324439c855ae109043ede38145ac1c2b3e53402440063,
                0xec60200148bfcd5800865ae3c1030006bc4a3b3ec202c06a]))
              (.leaf 2853 0x20006d3d59d7bbf6a17ae)))
          (.node
            (.node
              (.leaf 2854 0x399cdfc4120e45b4e)
              (.leaf 2855 (packHex 0 [
                0x40000000000000003baa0774a8c8d9999a3a6038800d0,
                0x34602000c47f0fa238753d6241020002a16809a02d55fba4])))
            (.node
              (.leaf 2856 (packHex 0 [
                0x140000000000,
                0x5e6b243685640067a853e327c58874006cb8c2020000000,
                0x477281712d18e8ad598218131005628181800efd,
                0x5e16e6dbe3889d000222080c0022d866b1a8d3c85eb00000,
                0xd830600171c8939ca9b1e42fc085000579b988be726792ae]))
              (.leaf 2857 0x10009fe79de471084d29e))))
        (.node
          (.node
            (.node
              (.leaf 2858 (packHex 0 [
                0x10000000000000d0ee439695e,
                0xce896b60b5488509ba06fc8c402000ba2299e554a8dacfe]))
              (.leaf 2859 (packHex 0 [
                0x10083b,
                0x665470f2432d92a008a000e862810003abc2878f42e72508])))
            (.node
              (.leaf 2860 (packHex 0 [
                0x400000,
                0x10e8c6863ea3b2affd43e34cb32043114414cb09040,
                0xd1f3925e63881968cc0002f0204000ed65496bfa51357e2]))
              (.leaf 2861 0x200109782e0be8941f81e)))
          (.node
            (.node
              (.leaf 2862 (packHex 0 [
                0x1200000000006a4ae4e73b55741,
                0x6ec41eee0364606e609ebcf1220000000000000ab0f59449,
                0x7d7d9e79ce00fdc4104b703513d2038000000000000023f2,
                0xfc1bd9597d7e1381fe83c0338011bf438615cda76213f6dd,
                0x37f57e011a002f78305002eab7920bcfe46596e0003f7102,
                0x801aacb484b529aec2300000548614004514fe1e53ca8d59,
                0x1820a000f5eedc5cd1c6962f4089000a379cf4c647d58232]))
              (.leaf 2863 (packHex 0 [
                0x10000000000000001672c4,
                0x2431a4364aac84501a8005e143010002a4088873cc58f4ac])))
            (.node
              (.leaf 2864 (packHex 0 [
                0x10b670,
                0x6dbf47c5d0788da0108002ac42810002e78b4b42dc27f0f6]))
              (.leaf 2865 (packHex 0 [
                0x108ad6,
                0x32ef3c6c03c9d0a0108002aa02810005e1f821152d9fd636]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2866 (packHex 0 [
                0x800000000000002c10bb2000,
                0x9d607e8f8ff3847041801a69238100093b3119bbd7227b02]))
              (.leaf 2867 (packHex 0 [
                0x30000000000001432d7754328ac57d105,
                0x2b2b0fc120c0c546c80406525d4f6a8ff3d32684010c001b,
                0x6c504004383b84f58481d6e2410300031ef52beb1c6c847a])))
            (.node
              (.leaf 2868 (packHex 0 [
                0x300000000003293362b5f1eb3d33dabb5,
                0xbb0328e4454715284905212dae56a13b630c453802880078,
                0x6060200105748f425513dd128103002140ddd0d306c242b8]))
              (.leaf 2869 (packHex 0 [
                0x1a8e62,
                0x3f9eab212b20a200174004b443010002c85e95c01073c5f2]))))
          (.node
            (.node
              (.leaf 2870 (packHex 0 [
                0x800000000000d8940481778ed70c78,
                0x2cedfaa3644d7057ee9120c0000000000000006ed47d0375,
                0xc08f0c0aa5c079001d248c080006395521a1038543d00004,
                0xd44040023c800bf4da92acf940840002644f17d9d50c321a]))
              (.leaf 2871 (packHex 0 [
                0x400000000000000086040d130d73cf9f102da033c00b4,
                0xf46020014c156a78c80095114102000332a1583dd70c660e])))
            (.node
              (.leaf 2872 (packHex 0 [
                0x8000000000000fc4c7922517,
                0x722b8b03b42089f0c7a0a9498401000817b77f1aa214ff26]))
              (.leaf 2873 (packHex 0 [
                0xc0000000000000071d5dc10a9dd79,
                0x262fc4ae0f40d4004a690e1000ea0fa0c315feb220000009,
                0x4408001445b099fcec671a100870007ab2eb995b6191012])))))
        (.node
          (.node
            (.node
              (.leaf 2874 (packHex 0 [
                0x800000000002ceed19ce657a,
                0xc10faf7ee1258e614e818fd08481000319d09fe807656ad4]))
              (.leaf 2875 (packHex 0 [
                0x600000000000232553,
                0xde76feeb24b3c5311071a62524290b3090a0000000000000,
                0x1c04f927f8a7924dcccf24e1180fd8064338e10187f4eab9,
                0xb2a0ec34d180360007a50a0c00fe8e04a3ce7d22f1000004,
                0xa8406001fcf220dead144dc441060002704a5e34cc903b32])))
            (.node
              (.leaf 2876 0x10002650cd1d8fcd28d34)
              (.leaf 2877 (packHex 0 [
                0x60,
                0x1088294cc83a69984c0003d420500082d313532702480ba]))))
          (.node
            (.node
              (.leaf 2878 (packHex 0 [
                0x30000000000001d0690dda336a8360f97,
                0xa50710613080d75d4804025f56be31eff1423f900114001d,
                0x145020015bfae1c0a1a45c8d410300026c7f788831e86282]))
              (.leaf 2879 0x3b54ad4e46baba66e))
            (.node
              (.leaf 2880 (packHex 0 [
                0x10000000000010436d6316bbc347f7f6be4b0a33c48,
                0x804ed11921c0000000000000624784ef653b8018c41abf42,
                0xd82db016ff91c300000000000000046b04ed50fc381e9dce,
                0x5780e60035af18281697505607078bac8be00480007d5142,
                0x8031f580ec0e0fbcccd100009208100080b56807a52e9124,
                0xe8208000cddef7afbc7c0361c0880005142f37f7337179ae]))
              (.leaf 2881 0x2585a691dc705c9c6))))))

/-- Kernel-checked Algorithm 1 certificate for `2818 ≤ b ≤ 2881`. -/
theorem certChunk_044_ok : ∃ node : CertNode, verifyNode node 2818 2881 = true :=
  ⟨certChunk_044, by decide⟩

private def certChunk_045 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2882 (packHex 0 [
                0x30000000000005116b7b96328d7dffc07,
                0xa90712015c010d548804032a286efcce0f1b2c94012c0021,
                0xc0502000a1abcb8329f9c3bcc10300070dc3941ea7cb1852]))
              (.leaf 2883 (packHex 0 [
                0x200000,
                0x6a3b3651d7f04c224cefd4b0e8101c0a33b08020,
                0xd5a18fa2b3cd3cdf4000128182000461b9e282e96270a6])))
            (.node
              (.leaf 2884 (packHex 0 [
                0x800000000000001ace91f1cf,
                0x48d0ccce2b4184103a00159d238100020e957047bb6eb91a]))
              (.leaf 2885 0x50003f5886b632479bea8)))
          (.node
            (.node
              (.leaf 2886 (packHex 0 [
                0x200000,
                0x47f3fe6bce60e2a1444784eb11a152010042c8020,
                0xab276105c1e6fa4bc0001741820007ac2b70e4796f10cc]))
              (.leaf 2887 0x4fc455367657bcb72))
            (.node
              (.leaf 2888 (packHex 0 [
                0x40000000000000002d4d91c8d0b27772545d604100106,
                0xd860200124b6267efc9f05b9c10200032d25b6d414a4ee22]))
              (.leaf 2889 (packHex 0 [
                0x1,
                0xcce8db9dd3839e356aacf66ec24847328aa5b,
                0xe121c00000000000057b2040cb8760b1cd89868e43c84470,
                0x2d242203000000000000000af444d18bc0d4b44301538145,
                0x5fb018283fa2072f07d34c431a10060000cad142001365,
                0x3cbb5d0fb71d0000d68810004e7ec287377bd12bd80000,
                0xe0308006607c934c0a604767808800025c0b54624cd0830e])))))
        (.node
          (.node
            (.node
              (.leaf 2890 (packHex 0 [
                0x22fea9,
                0x79a7db947e0a2ba013a0038ac3020009fe05ad8c90e2bfb4]))
              (.leaf 2891 (packHex 0 [
                0x100248,
                0x7b799c4d2dd91ba0076000b2e2810002ff63aa0835466d62])))
            (.node
              (.leaf 2892 (packHex 0 [
                0x8000000000118b78b112a4241f44ff668,
                0xacd7296459074c0a490c000000000000004b9ced224b5a2b,
                0x861c4cbe0e00bb803c9b0e100029eb21c779e3776e380007,
                0xdc4080002e2267a9a4e8084b40880075fbbe96bb45c07e66]))
              (.leaf 2893 0x100088a39821f4a9cbdd6)))
          (.node
            (.node
              (.leaf 2894 (packHex 0 [
                0x487c47b767082c6f09b9802880077,
                0x9c602000f7c6cc004b527cf041020002d3a86e7754724758]))
              (.leaf 2895 (packHex 0 [
                0x4891ead88ef1ea108d00402580069,
                0x14602002331ea8ca5c853ff8010200053ed8c9aff3a377b0])))
            (.node
              (.leaf 2896 (packHex 0 [
                0x8000000000000789738f48bc,
                0x5d8ba036676f88409a406e208401000270765b140d42ace0]))
              (.leaf 2897 0x10011aef2d70f752fba02)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2898 (packHex 0 [
                0xe0000000000034b5adb75227c597ffb55293e2d83c803a5,
                0x49018000000000000029d7a621073b69fbe73c6ec240212,
                0xd7dc1c29ee105842a6fdcf18bef00910018f81820003ca,
                0xe4320470221fb20001718810035f8ff95902f24665b80001,
                0x543080008bfcc7750fbdf87400870006918a8f06e3e15508]))
              (.leaf 2899 0x38d4926a1779d2978))
            (.node
              (.leaf 2900 (packHex 0 [
                0x80000000000000,
                0x16a9c6826377b9526438bee1401318088ad8e0c0362c28c2,
                0xcf094259ac802a0005118a080080b02c0322db2107700001,
                0x80304001081f7b7be125d74a00840004fda08c8d8628cb3a]))
              (.leaf 2901 0x2000227a8ae155fabfe6a)))
          (.node
            (.node
              (.leaf 2902 (packHex 0 [
                0x102ddd,
                0x7307224ee03abba00b00015d428100023704e0750d582e1a]))
              (.leaf 2903 (packHex 0 [
                0x10030a,
                0x2c5db7f8932a9200070000a5a2810002db196955fc444682])))
            (.node
              (.leaf 2904 (packHex 0 [
                0x70000000000395e5cb5,
                0x9d7df8c2477d7f85d522435704b407490c0000000000000c,
                0xe36f891fa37f0c5d3408961981b000f3430e140000000000,
                0x8db644bec1eb2f5ae7bc406d0018930c100228612f0,
                0x38f8b191f9801b80027b8a100049439ca2fc287a8d580002,
                0x306000c66a9e9dd81d6d1a010700021381c0a2c0885a3a]))
              (.leaf 2905 (packHex 0 [
                0x80000000000004b6a680113c,
                0x33748a791a5e85a05ae02d9fe38100021c43fe1b0dde26ce])))))
        (.node
          (.node
            (.node
              (.leaf 2906 0x100058d03b130511b9466)
              (.leaf 2907 (packHex 0 [
                0xc0000000000006b,
                0x5d0b4acef86e62a933bbda20c26281b0d710140000000000,
                0x4cc3f58531735217ccff1c0918027b80c1004d421d53,
                0x571eef22680228003a50a0c0036df442fcb07971f480002,
                0xac306001ceb174d34d2fadc041060003ff8200340aeef00e])))
            (.node
              (.leaf 2908 (packHex 0 [
                0x6000000000000a039a6a8d2e91a2a64d1,
                0x832712215fc111fc08080222a1cbc1f07fbc3f3c01300022,
                0x1c50600129ad93587c62acbe810600037868b39f4e53b5b2]))
              (.leaf 2909 0x200132125923aab1dc850)))
          (.node
            (.node
              (.leaf 2910 (packHex 0 [
                0x600000000000226b58,
                0xcd52cb2bc9ab736332b1741f101e75cc80a0000000000000,
                0x524b02364d28df3f5c8da60fc0da804e200e102e8a4a7b6,
                0xf21e67578680300006430a0c004689c8bc75c8a7aa500004,
                0x306002b467ceeba7843ffe41060003b569f4d222584cda]))
              (.leaf 2911 0x34d604b79ce4903be))
            (.node
              (.leaf 2912 (packHex 0 [
                0xc000000000018dfc50,
                0x83fdef7f1a68ca434ed20e328c44931c9140000000000000,
                0x25add472124d4e342746cde1501480099a18e20b713548fa,
                0x8e87afe6c68042800ac18a1c010e031a42ff222cfc580006,
                0x440c00271fc6161a594b43b410c001b9f0f92b6d6638ff8]))
              (.leaf 2913 (packHex 0 [
                0xa0000000000000,
                0xaf9c401bc0b6d4d13a6276a19c1b580f8350e11697e53cc0,
                0x947f861f968053800fc98c0c015dd76ac12bd74945880008,
                0x84060012690a9a271b635124105000eab29d728a1455198])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2914 (packHex 0 [
                0x140000,
                0x27c059b0a168093f5f87cbd0c45052003cff42020,
                0x2227f933a503d2f34c91180e7003639181,
                0x801e33202bcb9980aab20001818808000125fb2d6f064656,
                0x48206000a2c464330ad1f5dd8085002674baf33ecbe8b596]))
              (.leaf 2915 (packHex 0 [
                0x140000000000,
                0x2056bd36c71dd5fe01e513af3638c520860d959224000000,
                0x65564b53d227020577ee709c3a0405028acd204000,
                0xc94f8daa460df628a1d9883b032601115238,
                0x769f4311056eea7863bee013c00396430600861d659d6ffe,
                0x44de56007c000c0c2850009e5bba885956d2e16000143103,
                0x264366e4ce5879b74c0000220614005963f7b3da96acd7,
                0xc820a0006b8182874de20cd3008a000da0a43a24c19497b6])))
            (.node
              (.leaf 2916 0)
              (.leaf 2917 (packHex 0 [
                0xa00000000001150428,
                0x134682c363297de65071c629083072589100000000000000,
                0x4df607da59cd596b5428b60ec0c980445a8e1805f23e3fd,
                0xe9dabc3c82001f0003038a14003802d610f4859177100001,
                0x1030c0026f3e5ee2adc6831b408a000508ff678719c8c124]))))
          (.node
            (.node
              (.leaf 2918 (packHex 0 [
                0xa0000000000020564dac533df8e181,
                0x4deb91e22829081e86c1010000000000000000fd5364a164,
                0x3979282db0c073801b218c0c00de5d5150168a74fdf0000c,
                0xc4060017a09d16a7a185c0341050006514df734706107ee]))
              (.leaf 2919 (packHex 0 [
                0x6000000000208a578eb7edfae1c6fcdb4f,
                0x9532a247787a279890a0000000000000fff3501700f2436a,
                0x9ebb76619c1b580f88c0e100000000000000007d508f9dc0,
                0x83f4e67ad8c053800fcd8c0c004fc19333ba497a09f80008,
                0x84060006c6fcd77e42958a54106001de96177ac620989b0])))
            (.node
              (.leaf 2920 (packHex 0 [
                0xc000000000011daea1,
                0x22bd7ff71f2ae17bc520e329c44bb4c9140000000000000,
                0x5e815da09bee929cf10c4ca1501480099e98e20fd4d5cf22,
                0x8609ebdb550042800ac50a18004f5b2fbd62fab9b9080006,
                0x440c000d851aa669d160e7e410c000a9bc83446e6226f52]))
              (.leaf 2921 0xaa252a0e5e6cc499a))))
        (.node
          (.node
            (.node
              (.leaf 2922 (packHex 0 [
                0x6000000000001ce406,
                0x3b9e9cf1c469b23dfe91741f201e909880a0000000000000,
                0x18e50636d6859fddcfcf63e0fc0db004e570e1020ead3a71,
                0xbd21cdfc9600300006460a0c00554c1a560e43a332a00004,
                0x4306001d28bcdf64cd97bf80106000621eecec6351889d8]))
              (.leaf 2923 (packHex 0 [
                0x80000000000000e5d6f8ff05,
                0xd3f6f7a67517858057a02aea038100034ca416375e0b8fe2])))
            (.node
              (.leaf 2924 (packHex 0 [
                0x60000000000005b4248caf93a58dad7cd,
                0xacfd122160c1133d880804679319fe26be91064801300022,
                0x345060023819ad8e93077eb2c106001b8c382b06bfce29e8]))
              (.leaf 2925 (packHex 0 [
                0xc00000000000085,
                0x6ac7f2eb21bc827b2f4c2220c26481b31210140000000000,
                0x28a614c2aaa317a9542a7c0920027e20c100431b1764,
                0xabc12d07b700228003a80a0c0015c104c17fccbb47a80002,
                0xac306004bd42dd7da6c410014106000556a5c1c6c6660fbc]))))
          (.node
            (.node
              (.leaf 2926 (packHex 0 [
                0x20,
                0x63d3b8f5ef190b5a800008722010003e36054c2d0522324]))
              (.leaf 2927 (packHex 0 [
                0x80000000000001b38d9e2074,
                0x4faa543afe9b861063c0353863810006ac5f796f257d4560])))
            (.node
              (.leaf 2928 (packHex 0 [
                0x7000000000073ab0a83,
                0x96294b9105f02d1f7922635b44bdfac90c0000000000000e,
                0x69530f14558198875d463e19c1b200f4ef8e140000000000,
                0x7db4a17f1fa9663f9181c06d8018b58c1002c483a2c,
                0x865d9c67fc001b80027e0a1000840a1a106991f187400002,
                0x3080013e76f9b8a954af01c1070002bfea3ccc1a77ea9e]))
              (.leaf 2929 0x100021093de3bb8abcf0e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2930 (packHex 0 [
                0x200462,
                0x792a99daf4c1b8e0074000afc2830073bc1f0bd00b54c944]))
              (.leaf 2931 (packHex 0 [
                0x100982,
                0xcc2b47cc162d4160088000e542810019ba6bca11aa16a9a8])))
            (.node
              (.leaf 2932 (packHex 0 [
                0x400000,
                0x9c8c5a5854e673546380cd0a0099c044f787040,
                0x132c4955e1effe3d1c0000c0185007716e8770aa587d1a6]))
              (.leaf 2933 (packHex 0 [
                0x3000000000000000839d89,
                0xe1ecaf37cb58e510240009c2a3040003c8aec07227eefad0]))))
          (.node
            (.node
              (.leaf 2934 (packHex 0 [
                0xe000000000006ab05ef04a70fb972f011a66a2dc3cf83b0,
                0x9b901800000000000003f0a0ba2993be151c37504c240216,
                0xda181c29da249adb2e4eb5c004f009200192d182001163,
                0xd4c4e60d844ac2000174081000650f49da63998812e00001,
                0x543080040817d242e344b52b80870002e1d7ea61a7cfa556]))
              (.leaf 2935 0x970328ee997b6d5ba))
            (.node
              (.leaf 2936 (packHex 0 [
                0x55a65b85e7cca9c1fb79002f8009c,
                0x14602000dcdefbefa2a46b4a810200053c8315417df7e458]))
              (.leaf 2937 (packHex 0 [
                0x101327,
                0x6d1c01a38d3a0000094001084281000421fdf73d5373ffc8])))))
        (.node
          (.node
            (.node
              (.leaf 2938 (packHex 0 [
                0x3000000000000088e44765184379e2f58,
                0x88f90fe125c0cb010804017ce5093176e950328c010c001b,
                0xec502000b5d678d5bc9bc782c103000724120a82ffd73b7e]))
              (.leaf 2939 0x2f8c9b374d8a1b06e))
            (.node
              (.leaf 2940 (packHex 0 [
                0xc0000000000000041a7315c04bd7a,
                0xc5f6a7a60e00bd003d718e100535eaeac4ecdd9a4e280007,
                0xec408002df727c799523afee40870002a4797916eaf6fae2]))
              (.leaf 2941 (packHex 0 [
                0x3000000000000009e1de1b9b1,
                0x1a0077c55d9f84e04980200ec38700073ca7d1f71e4177ee]))))
          (.node
            (.node
              (.leaf 2942 0x1c5c847db77933758c)
              (.leaf 2943 (packHex 0 [
                0x1,
                0x61ac433d828bef30f95903218e49074a8ae14,
                0x6121c00000000000025f9efde99b5675f7b6bf1dc3d04540,
                0x2dfc22030000000000000006cf04dc3b64bfa1866fb78148,
                0x612d18284ece8a43ce08e775be60061000cd51420022f2,
                0x14f98787227f810000d88810002c9b96b6f0f07a8e280000,
                0xe4308009d0c4c0153b8bfac9c0880086783ea83ad4b86a3a])))
            (.node
              (.leaf 2944 (packHex 0 [
                0x400000,
                0x667a393735d65d2531a90cb310c13c00e53088040,
                0x178b9a55df5bec48d400016018400023c5e2e0fc83c79e2]))
              (.leaf 2945 (packHex 0 [
                0x140000,
                0x27714fd7a5ebda87b4a911efc4705570414472020,
                0x144cfbdebccc897cda70080ef003938181,
                0x803103e311bdcf66ba39000191080c0011661813dbfff5ff,
                0x9820600198d2044338f7880ac0850002631607d7d36e9a1a])))))))

/-- Kernel-checked Algorithm 1 certificate for `2882 ≤ b ≤ 2945`. -/
theorem certChunk_045_ok : ∃ node : CertNode, verifyNode node 2882 2945 = true :=
  ⟨certChunk_045, by decide⟩

end Papers.arxiv_2406_06191
