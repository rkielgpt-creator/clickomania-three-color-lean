module
public import ClickomaniaParseTree
public import SameGame.Grammar
@[expose] public section

namespace ClickomaniaBinaryNames
set_option backward.isDefEq.respectTransparency false
open List Symbol ClickomaniaPumping
inductive Tok where
  | bit : Bool→Tok
  | hash
  | dollar
  deriving DecidableEq

def bits (u : List Bool) : List Tok := u.map Tok.bit
@[simp] theorem bits_nil : bits []=[] := rfl
@[simp] theorem bits_cons (b : Bool) (u : List Bool) :
    bits (b::u)=Tok.bit b::bits u := rfl
theorem bits_append (u v : List Bool) : bits (u++v)=bits u++bits v := by simp [bits]
theorem bits_inj {u v : List Bool} (h:bits u=bits v) : u=v := by
  induction u generalizing v with
  | nil => simpa [bits] using h.symm
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [bits_cons,List.cons.injEq,Tok.bit.injEq] at h
      obtain ⟨rfl,h⟩:=h
      rw [ih h]

theorem bits_no_hash (u : List Bool) : Tok.hash∉bits u := by simp [bits]
theorem bits_no_dollar (u : List Bool) : Tok.dollar∉bits u := by simp [bits]

abbrev Tile := List Bool × List Bool

def rawTile (t : Tile) : List Tok := bits t.1++[Tok.hash]++bits t.2++[Tok.dollar]
def encodeTiles (ts : List Tile) : List Tok := ts.flatMap rawTile

def symmetricTile (u : List Bool) : Tile := (u.reverse,u)

def expand (w : List (List Bool)) : List Tok := encodeTiles (w.map symmetricTile)

@[simp] theorem encode_nil : encodeTiles []=[] := rfl
@[simp] theorem encode_cons (t : Tile) (ts : List Tile) :
    encodeTiles (t::ts)=rawTile t++encodeTiles ts := rfl
theorem encode_append (ts us : List Tile) :
    encodeTiles (ts++us)=encodeTiles ts++encodeTiles us := by simp [encodeTiles]

theorem take_hash (u : List Bool) (v : List Tok) :
    (bits u++Tok.hash::v).takeWhile (· != Tok.hash)=bits u := by
  rw [List.takeWhile_append_of_pos]
  · simp
  · intro a ha
    have hn : a≠Tok.hash := by intro h;subst a;exact bits_no_hash u ha
    simpa using hn

theorem take_dollar (u v : List Bool) (w : List Tok) :
    (rawTile (u,v)++w).takeWhile (· != Tok.dollar)=bits u++[Tok.hash]++bits v := by
  simp only [rawTile,Prod.fst,Prod.snd,List.append_assoc,List.singleton_append]
  have h : ∀ a∈bits u++[Tok.hash]++bits v,a != Tok.dollar := by
    intro a ha
    have hn : a≠Tok.dollar := by
      intro h;subst a;simp [bits_no_dollar] at ha
    simpa using hn
  rw [← List.append_assoc (bits u) (Tok.hash::bits v) (Tok.dollar::w)]
  have he : bits u++Tok.hash::bits v=bits u++[Tok.hash]++bits v := by simp
  rw [he,List.takeWhile_append_of_pos h]
  simp

theorem body_inj {u v a b : List Bool}
    (h:bits u++[Tok.hash]++bits v=bits a++[Tok.hash]++bits b) :
    u=a ∧ v=b := by
  have hh:=congrArg (List.takeWhile (· != Tok.hash)) h
  simp only [List.append_assoc,List.singleton_append,take_hash] at hh
  have hu:=bits_inj hh
  subst a
  have hv : bits v=bits b := by exact List.append_inj_right h rfl
  exact ⟨rfl,bits_inj hv⟩

theorem encode_inj {ts us : List Tile} (h : encodeTiles ts=encodeTiles us) :
    ts=us := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons t us => simp [rawTile] at h
  | cons t ts ih =>
    cases us with
    | nil => simp [rawTile] at h
    | cons u us =>
      obtain ⟨a,b⟩:=t;obtain ⟨c,d⟩:=u
      have hh:=congrArg (List.takeWhile (· != Tok.dollar)) h
      simp only [encode_cons,take_dollar] at hh
      obtain ⟨rfl,rfl⟩:=body_inj hh
      have ht : encodeTiles ts=encodeTiles us := by
        exact List.append_inj_right h rfl
      rw [ih ht]

/-- A parse in which the first and second copies of a tile's name need
not yet agree. The two match intervals have nested winning gaps, and
the two halves of each intermediate tile can be compared separately. -/
inductive TileParse : List Tile→Prop where
  | empty : TileParse []
  | pair (u v x : List Bool) {a b : List Tile}
      (ha : TileParse a) (hb : TileParse b) :
      TileParse ((u,v)::a++(v.reverse,x)::b)
  | triple (u v x y : List Bool) {a b c : List Tile}
      (ha : TileParse a) (hb : TileParse b) (hc : TileParse c) :
      TileParse ((u,v)::a++(v.reverse,x)::b++(x.reverse,y)::c)

def Symmetric (ts : List Tile) : Prop := ∀ t∈ts,t.1=t.2.reverse

theorem symmetric_map (w : List (List Bool)) : Symmetric (w.map symmetricTile) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
  rfl

theorem TileParse.parse {ts : List Tile} (h : TileParse ts) (hs : Symmetric ts) :
    SameGame.Grammar.Parse (ts.map Prod.snd) := by
  induction h with
  | empty => exact .empty
  | @pair u v x a b ha hb ihA ihB =>
    have hA : Symmetric a := by intro t ht;exact hs t (by simp [ht])
    have hB : Symmetric b := by intro t ht;exact hs t (by simp [ht])
    have he : v.reverse=x.reverse := hs (v.reverse,x) (by simp)
    have hv : v=x := List.reverse_injective he
    subst x
    simpa using SameGame.Grammar.Parse.pair v (ihA hA) (ihB hB)
  | @triple u v x y a b c ha hb hc ihA ihB ihC =>
    have hA : Symmetric a := by intro t ht;exact hs t (by simp [ht])
    have hB : Symmetric b := by intro t ht;exact hs t (by simp [ht])
    have hC : Symmetric c := by intro t ht;exact hs t (by simp [ht])
    have h1 : v.reverse=x.reverse := hs (v.reverse,x) (by simp)
    have h2 : x.reverse=y.reverse := hs (x.reverse,y) (by simp)
    have e1 : v=x := List.reverse_injective h1
    have e2 : x=y := List.reverse_injective h2
    subst x y
    simpa using SameGame.Grammar.Parse.triple v (ihA hA) (ihB hB) (ihC hC)

theorem toTileParse {w : List (List Bool)} (h : SameGame.Grammar.Parse w) :
    TileParse (w.map symmetricTile) := by
  induction h with
  | empty => exact .empty
  | pair x ha hb ihA ihB =>
    simpa [symmetricTile] using TileParse.pair x.reverse x x ihA ihB
  | triple x ha hb hc ihA ihB ihC =>
    simpa [symmetricTile,List.append_assoc] using TileParse.triple x.reverse x x x ihA ihB ihC

theorem tileparse_iff (w : List (List Bool)) :
    TileParse (w.map symmetricTile) ↔ SameGame.Win w := by
  constructor
  · intro h
    have hp:=h.parse (symmetric_map w)
    have he : (w.map symmetricTile).map Prod.snd=w := by
      simp [List.map_map,symmetricTile,Function.comp_def]
    rw [he] at hp
    exact hp.win
  · intro h
    exact toTileParse (SameGame.Grammar.parse h)

/-- A single finite grammar for all binary color names. A matched segment
generates u, dollar, a recursively winning interval, and reverse u.
The spare first and last copies of a name are skipped. -/
inductive NT where
  | whole
  | skip
  | mate
  deriving DecidableEq

abbrev Sym := Symbol Tok NT
def W : Sym := nonterminal .whole
def S : Sym := nonterminal .skip
def M : Sym := nonterminal .mate
def H : Sym := terminal .hash
def D : Sym := terminal .dollar
def B (b : Bool) : Sym := terminal (.bit b)

def wholeNil : ContextFreeRule Tok NT := ⟨.whole,[]⟩
def wholePair : ContextFreeRule Tok NT := ⟨.whole,[S,H,M,H,S,D,W]⟩
def wholeTriple : ContextFreeRule Tok NT := ⟨.whole,[S,H,M,H,M,H,S,D,W]⟩
def skipNil : ContextFreeRule Tok NT := ⟨.skip,[]⟩
def skipBit (b : Bool) : ContextFreeRule Tok NT := ⟨.skip,[B b,S]⟩
def mateNil : ContextFreeRule Tok NT := ⟨.mate,[D,W]⟩
def mateBit (b : Bool) : ContextFreeRule Tok NT := ⟨.mate,[B b,M,B b]⟩

def ruleList : List (ContextFreeRule Tok NT) :=
  [wholeNil,wholePair,wholeTriple,skipNil,skipBit false,skipBit true,mateNil,mateBit false,mateBit true]

noncomputable def cfg : ContextFreeGrammar Tok := by
  classical
  exact ⟨NT,.whole,ruleList.toFinset⟩

theorem mem_cfg {r : ContextFreeRule Tok NT} :
    r∈cfg.rules ↔ r=wholeNil ∨ r=wholePair ∨ r=wholeTriple ∨ r=skipNil ∨
      r=skipBit false ∨ r=skipBit true ∨ r=mateNil ∨ r=mateBit false ∨ r=mateBit true := by
  classical
  change r∈ruleList.toFinset ↔ _
  simp [ruleList]

def Sem : Sym→List Tok→Prop
  | .terminal x, w => w=[x]
  | .nonterminal .whole, w => ∃ ts,TileParse ts ∧ w=encodeTiles ts
  | .nonterminal .skip, w => ∃ u,w=bits u
  | .nonterminal .mate, w =>
      ∃ u ts,TileParse ts ∧ w=bits u++[.dollar]++encodeTiles ts++bits u.reverse

inductive SF : List Sym→List Tok→Prop where
  | nil : SF [] []
  | cons {s ss u v} (h : Sem s u) (tail : SF ss v) : SF (s::ss) (u++v)

theorem SF.peel {s ss w} (h : SF (s::ss) w) :
    ∃ u v,Sem s u ∧ SF ss v ∧ w=u++v := by
  cases h with
  | cons hd tl => exact ⟨_,_,hd,tl,rfl⟩

theorem SF.peelTerm {x ss w} (h : SF (terminal x::ss) w) :
    ∃ v,SF ss v ∧ w=x::v := by
  obtain ⟨u,v,hu,hv,rfl⟩:=h.peel
  change u=[x] at hu
  subst u
  exact ⟨v,hv,rfl⟩

theorem SF.peelSkip {ss w} (h : SF (S::ss) w) :
    ∃ u v,SF ss v ∧ w=bits u++v := by
  obtain ⟨u,v,hu,hv,rfl⟩:=h.peel
  obtain ⟨x,rfl⟩:=(show ∃ x,u=bits x from hu)
  exact ⟨x,v,hv,rfl⟩

theorem SF.peelWhole {ss w} (h : SF (W::ss) w) :
    ∃ ts v,TileParse ts ∧ SF ss v ∧ w=encodeTiles ts++v := by
  obtain ⟨u,v,hu,hv,rfl⟩:=h.peel
  obtain ⟨ts,ht,rfl⟩:=(show ∃ ts,TileParse ts ∧ u=encodeTiles ts from hu)
  exact ⟨ts,v,ht,hv,rfl⟩

theorem SF.peelMate {ss w} (h : SF (M::ss) w) :
    ∃ u ts v,TileParse ts ∧ SF ss v ∧
      w=bits u++[.dollar]++encodeTiles ts++bits u.reverse++v := by
  obtain ⟨u,v,hu,hv,rfl⟩:=h.peel
  obtain ⟨x,ts,ht,rfl⟩:=(show ∃ x ts,TileParse ts ∧ u=bits x++[.dollar]++encodeTiles ts++bits x.reverse from hu)
  exact ⟨x,ts,v,ht,hv,rfl⟩

theorem SF.nil_word {w} (h : SF [] w) : w=[] := by cases h;rfl

theorem whole_pair_sound {w} (h : SF wholePair.output w) : Sem W w := by
  change SF [S,H,M,H,S,D,W] w at h
  obtain ⟨u,w1,h1,e1⟩:=h.peelSkip
  obtain ⟨w2,h2,e2⟩:=h1.peelTerm
  obtain ⟨v,a,w3,ha,h3,e3⟩:=h2.peelMate
  obtain ⟨w4,h4,e4⟩:=h3.peelTerm
  obtain ⟨x,w5,h5,e5⟩:=h4.peelSkip
  obtain ⟨w6,h6,e6⟩:=h5.peelTerm
  obtain ⟨b,z,hb,h7,e7⟩:=h6.peelWhole
  have hz:=h7.nil_word
  change ∃ ts,TileParse ts ∧ w=encodeTiles ts
  refine ⟨_,TileParse.pair u v x ha hb,?_⟩
  rw [e1,e2,e3,e4,e5,e6,e7,hz]
  simp [encode_append,rawTile,List.append_assoc]

theorem whole_triple_sound {w} (h : SF wholeTriple.output w) : Sem W w := by
  change SF [S,H,M,H,M,H,S,D,W] w at h
  obtain ⟨u,w1,h1,e1⟩:=h.peelSkip
  obtain ⟨w2,h2,e2⟩:=h1.peelTerm
  obtain ⟨v,a,w3,ha,h3,e3⟩:=h2.peelMate
  obtain ⟨w4,h4,e4⟩:=h3.peelTerm
  obtain ⟨x,b,w5,hb,h5,e5⟩:=h4.peelMate
  obtain ⟨w6,h6,e6⟩:=h5.peelTerm
  obtain ⟨y,w7,h7,e7⟩:=h6.peelSkip
  obtain ⟨w8,h8,e8⟩:=h7.peelTerm
  obtain ⟨c,z,hc,h9,e9⟩:=h8.peelWhole
  have hz:=h9.nil_word
  change ∃ ts,TileParse ts ∧ w=encodeTiles ts
  refine ⟨_,TileParse.triple u v x y ha hb hc,?_⟩
  rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,hz]
  simp [encode_append,rawTile,List.append_assoc]

theorem skip_bit_sound {w} (b : Bool) (h : SF (skipBit b).output w) : Sem S w := by
  change SF [B b,S] w at h
  obtain ⟨w1,h1,e1⟩:=h.peelTerm
  obtain ⟨u,z,h2,e2⟩:=h1.peelSkip
  have hz:=h2.nil_word
  exact ⟨b::u,by rw [e1,e2,hz];simp⟩

theorem mate_nil_sound {w} (h : SF mateNil.output w) : Sem M w := by
  change SF [D,W] w at h
  obtain ⟨w1,h1,e1⟩:=h.peelTerm
  obtain ⟨ts,z,ht,h2,e2⟩:=h1.peelWhole
  have hz:=h2.nil_word
  exact ⟨[],ts,ht,by rw [e1,e2,hz];simp⟩

theorem mate_bit_sound {w} (b : Bool) (h : SF (mateBit b).output w) : Sem M w := by
  change SF [B b,M,B b] w at h
  obtain ⟨w1,h1,e1⟩:=h.peelTerm
  obtain ⟨u,ts,w2,ht,h2,e2⟩:=h1.peelMate
  obtain ⟨z,h3,e3⟩:=h2.peelTerm
  have hz:=h3.nil_word
  exact ⟨b::u,ts,ht,by rw [e1,e2,e3,hz];simp [bits_append,List.append_assoc]⟩

theorem rule_sound {r : ContextFreeRule Tok NT} {w}
    (hr : r∈cfg.rules) (h : SF r.output w) : Sem (nonterminal r.input) w := by
  rcases mem_cfg.mp hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases h;exact ⟨[],.empty,rfl⟩
  · exact whole_pair_sound h
  · exact whole_triple_sound h
  · cases h;exact ⟨[],rfl⟩
  · exact skip_bit_sound false h
  · exact skip_bit_sound true h
  · exact mate_nil_sound h
  · exact mate_bit_sound false h
  · exact mate_bit_sound true h

mutual
theorem treeSound {s w i n} (t : PTree cfg s w i n) : Sem s w := by
  cases t with
  | leaf a => rfl
  | branch r hr forest => exact rule_sound hr (forestSound forest)
termination_by 2*n
decreasing_by omega

theorem forestSound {ss w i n} (t : PForest cfg ss w i n) : SF ss w := by
  cases t with
  | nil => exact .nil
  | cons hd tl =>
    have hp:=hd.size_pos
    exact .cons (treeSound hd) (forestSound tl)
termination_by 2*n+1
decreasing_by all_goals omega
end

theorem skipTree (u : List Bool) : ∃ h n,PTree cfg S (bits u) h n := by
  induction u with
  | nil =>
    have hr : skipNil∈cfg.rules := mem_cfg.mpr (by simp)
    exact ⟨_,_,PTree.branch (g:=cfg) skipNil hr PForest.nil⟩
  | cons b u ih =>
    obtain ⟨h,n,t⟩:=ih
    have hr : skipBit b∈cfg.rules := mem_cfg.mpr (by cases b <;> simp)
    have kids := PForest.cons (PTree.leaf (Tok.bit b)) (PForest.cons t PForest.nil)
    have tree := PTree.branch (g:=cfg) (skipBit b) hr kids
    exact ⟨_,_,by simpa [skipBit,S] using tree⟩

theorem mateTree (u : List Bool) {ts : List Tile} {i k}
    (t : PTree cfg W (encodeTiles ts) i k) :
    ∃ h n,PTree cfg M (bits u++[.dollar]++encodeTiles ts++bits u.reverse) h n := by
  induction u with
  | nil =>
    have hr : mateNil∈cfg.rules := mem_cfg.mpr (by simp)
    have kids:=PForest.cons (PTree.leaf Tok.dollar) (PForest.cons t PForest.nil)
    have tree:=PTree.branch (g:=cfg) mateNil hr kids
    exact ⟨_,_,by simpa [mateNil,M] using tree⟩
  | cons b u ih =>
    obtain ⟨h,n,t'⟩:=ih
    have hr : mateBit b∈cfg.rules := mem_cfg.mpr (by cases b <;> simp)
    have kids := PForest.cons (PTree.leaf (Tok.bit b)) (PForest.cons t'
      (PForest.cons (PTree.leaf (Tok.bit b)) PForest.nil))
    have tree:=PTree.branch (g:=cfg) (mateBit b) hr kids
    exact ⟨_,_,by simpa [mateBit,M,bits_append,List.append_assoc] using tree⟩

theorem TileParse.toTree {ts : List Tile} (h : TileParse ts) :
    ∃ i n,PTree cfg W (encodeTiles ts) i n := by
  induction h with
  | empty =>
    have hr : wholeNil∈cfg.rules := mem_cfg.mpr (by simp)
    exact ⟨_,_,PTree.branch (g:=cfg) wholeNil hr PForest.nil⟩
  | @pair u v x a b ha hb ihA ihB =>
    obtain ⟨iA,nA,tA⟩:=ihA
    obtain ⟨iB,nB,tB⟩:=ihB
    obtain ⟨iU,nU,tU⟩:=skipTree u
    obtain ⟨iV,nV,tV⟩:=mateTree v tA
    obtain ⟨iX,nX,tX⟩:=skipTree x
    have kids := PForest.cons tU (PForest.cons (PTree.leaf Tok.hash)
      (PForest.cons tV (PForest.cons (PTree.leaf Tok.hash)
      (PForest.cons tX (PForest.cons (PTree.leaf Tok.dollar)
      (PForest.cons tB PForest.nil))))))
    have hr : wholePair∈cfg.rules := mem_cfg.mpr (by simp)
    have tree:=PTree.branch (g:=cfg) wholePair hr kids
    exact ⟨_,_,by simpa [wholePair,wholeTriple,W,encode_append,rawTile,List.append_assoc] using tree⟩
  | @triple u v x y a b c ha hb hc ihA ihB ihC =>
    obtain ⟨iA,nA,tA⟩:=ihA
    obtain ⟨iB,nB,tB⟩:=ihB
    obtain ⟨iC,nC,tC⟩:=ihC
    obtain ⟨iU,nU,tU⟩:=skipTree u
    obtain ⟨iV,nV,tV⟩:=mateTree v tA
    obtain ⟨iX,nX,tX⟩:=mateTree x tB
    obtain ⟨iY,nY,tY⟩:=skipTree y
    have kids := PForest.cons tU (PForest.cons (PTree.leaf Tok.hash)
      (PForest.cons tV (PForest.cons (PTree.leaf Tok.hash)
      (PForest.cons tX (PForest.cons (PTree.leaf Tok.hash)
      (PForest.cons tY (PForest.cons (PTree.leaf Tok.dollar)
      (PForest.cons tC PForest.nil))))))))
    have hr : wholeTriple∈cfg.rules := mem_cfg.mpr (by simp)
    have tree:=PTree.branch (g:=cfg) wholeTriple hr kids
    exact ⟨_,_,by simpa [wholePair,wholeTriple,W,encode_append,rawTile,List.append_assoc] using tree⟩

theorem cfg_equiv_tiles (ts : List Tile) :
    encodeTiles ts∈cfg.language ↔ TileParse ts := by
  rw [PTree.language]
  constructor
  · rintro ⟨i,n,t⟩
    obtain ⟨us,hu,he⟩:=(show ∃ us,TileParse us ∧ encodeTiles ts=encodeTiles us from treeSound t)
    rw [encode_inj he]
    exact hu
  · intro h
    exact h.toTree

theorem cfg_equiv (w : List (List Bool)) :
    expand w∈cfg.language ↔ SameGame.Win w :=
  (cfg_equiv_tiles _).trans (tileparse_iff w)

def nameInputLength (w : List (List Bool)) : ℕ := (w.map (fun u=>u.length+1)).sum

theorem expansion_length (w : List (List Bool)) :
    (expand w).length=2*nameInputLength w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    simp only [expand,List.map_cons,encode_cons,List.length_append,symmetricTile,rawTile,
      List.length_singleton,bits,List.length_map,List.length_reverse] at *
    simp [nameInputLength] at *
    omega

/-- One fixed finite context-free target accepts the image of the literal
binary-name expansion exactly when the original row wins. Its expanded
length is exactly twice the bit-and-delimiter input length. -/
theorem binary_name_target :
    ∃ g : ContextFreeGrammar Tok, ∀ w : List (List Bool),
      (expand w∈g.language ↔ SameGame.Win w) ∧ (expand w).length=2*nameInputLength w :=
  ⟨cfg,fun w=>⟨cfg_equiv w,expansion_length w⟩⟩

end ClickomaniaBinaryNames
