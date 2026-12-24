BEST | PARTIAL_CLOSURE packaged: conj:first_variables_enough for ALL n=3 (2<=d1<=d2<=d3, all D in [d1,d1+d2+d3-2]) proved; local repo release_kling_macaulay_n3 ready.
PROVED | Lean 4.37.1 audit PASS: 20 theorems, 0 warnings, 0 sorry, 0 custom axioms, 0 uninhabited structures; bash verify/replay.sh exit 0; exact Python verifier PASS: 135 exact Z dets d_i<=5 (max 105x105; det=6 at L=[[1,0,0],[1,1,0],[2,3,1]], (2,2,2),D=2), 135 beta_D bijections, non-generic L_ng in(LDU)=in(L_ng)!=in(UDL), ex:not det=0 & replaced-row det=2431802545924752!=0, 4/4 Red-Beam mutants caught.
RULED_OUT | Powers-of-linear-forms proof strategy cannot settle all n>=4: exact det [alpha_4|beta_4]=0 at n=4, d=(3,3,3,3), D=4.
FILES | LICENSE README.md PROOF.md DECISION_CARD.md PACKAGING_READY.md STATE.md lean/KlingMacaulayN3.lean verify/verify_macaulay_n3.py verify/replay.sh
CHECKS | GFM /markdown README/PROOF exit 0: raw_dollar=[], raw_tex=[], zero operatorname; USER_PATH_LEAKS=0; BINARIES=0; local git repo committed on main, NOT pushed.
NEXT | Human/packager may add remote origin and push to GitHub; n>=4 and conj:Non-vanishing_tails remain open.
