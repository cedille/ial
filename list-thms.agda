module list-thms where

-- see list-thms2 for more 

open import bool
open import bool-thms
open import bool-thms2
open import bool-relations
open import functions
open import list
open import nat
open import nat-thms
open import product-thms
open import logic

++[] : ∀{ℓ}{A : Set ℓ} → (l : 𝕃 A) → l ++ [] ≡ l
++[] [] = refl
++[] (x :: xs) rewrite ++[] xs = refl

++-assoc : ∀ {ℓ}{A : Set ℓ} (l1 l2 l3 : 𝕃 A) → 
           (l1 ++ l2) ++ l3 ≡ l1 ++ (l2 ++ l3)
++-assoc [] l2 l3 = refl
++-assoc (x :: xs) l2 l3 rewrite ++-assoc xs l2 l3 = refl

length-++ : ∀{ℓ}{A : Set ℓ}(l1 l2 : 𝕃 A) → 
            length (l1 ++ l2) ≡ (length l1) + (length l2)
length-++ [] l2 = refl
length-++ (h :: t) l2 rewrite length-++ t l2 = refl

map-append : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} → 
             (f : A → B) (l1 l2 : 𝕃 A) → 
             map f (l1 ++ l2) ≡ (map f l1) ++ (map f l2)
map-append f [] l2 = refl
map-append f (x :: xs) l2 rewrite map-append f xs l2 = refl

map-compose : ∀ {ℓ ℓ' ℓ''} {A : Set ℓ} {B : Set ℓ'}{C : Set ℓ''} → 
             (f : B → C) (g : A → B) (l : 𝕃 A) → 
             map f (map g l) ≡ map (f ∘ g) l
map-compose f g [] = refl
map-compose f g (x :: xs) rewrite map-compose f g xs = refl

foldr-append : ∀{ℓ₁ ℓ₂}{A : Set ℓ₁}{B : Set ℓ₂}{l₁ l₂ : 𝕃 (A → 𝕃 B)}{a : A}
  → (foldr (λ f → _++_ (f a)) [] l₁) ++ (foldr (λ f → _++_ (f a)) [] l₂) ≡ foldr (λ f → _++_ (f a)) [] (l₁ ++ l₂)
foldr-append {l₁ = []}{_}{a} = refl
foldr-append {l₁ = x :: l₁}{l₂}{a}
 rewrite
    ++-assoc (x a) (foldr (λ f → _++_ (f a)) [] l₁) (foldr (λ f → _++_ (f a)) [] l₂)
  | foldr-append {l₁ = l₁}{l₂}{a}
 = refl
 
invert𝕃 : ∀{ℓ}{A : Set ℓ}{t : A}{ts : 𝕃 A} → t :: ts ≢ []
invert𝕃 ()

invert++ : ∀{A : Set}{a : A}{x y z : 𝕃 A} →
           x ≢ (z ++ a :: y) ++ x
invert++ {A} {a} {x} {y} {z} eq with +≢ (length x) ((length y) + length z)
invert++ {A} {a} {x} {y} {z} eq | p = p h
 where h : length x ≡ length x + suc (length y + length z)
       h with cong length eq 
       h | q rewrite length-++ (z ++ (a :: y)) x
                   | length-++ z (a :: y)
                   | +comm ((length z) + suc (length y)) (length x)
                   | +suc (length z) (length y)
                   | +comm (length z) (length y) = q 

invert++2 : ∀{A : Set}{a : A}{x y : 𝕃 A} →
           x ≢ y ++ a :: x
invert++2{A}{a}{x}{y} u with +≢ (length x) (length y)
invert++2{A}{a}{x}{y} u | p = p h
 where h : length x ≡ length x + suc (length y)
       h with cong length u 
       h | q rewrite length-++ y (a :: x)
                   | +suc (length y) (length x)
                   | +comm (length y) (length x)
                   | sym (+suc (length x) (length y)) = q

length-repeat : ∀{ℓ}{A : Set ℓ} (n : ℕ) (a : A) → length (repeat n a) ≡ n
length-repeat 0 a = refl
length-repeat (suc n) a rewrite length-repeat n a = refl

map-repeat : ∀ {ℓ ℓ'}{A : Set ℓ}{B : Set ℓ'}(n : ℕ)(a : A)(f : A → B) → map f (repeat n a) ≡ repeat n (f a)
map-repeat 0 a f = refl
map-repeat (suc x) a f rewrite map-repeat x a f = refl

length-map : ∀{ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} (f : A → B)(l : 𝕃 A) → length (map f l) ≡ length l
length-map f [] = refl
length-map f (head :: tail) rewrite length-map f tail = refl

length-reverse-helper : ∀{ℓ}{A : Set ℓ}(h l : 𝕃 A) → 
                      length (reverse-helper h l) ≡ length h + length l
length-reverse-helper h [] rewrite +0 (length h) = refl
length-reverse-helper h (x :: xs) rewrite length-reverse-helper (x :: h) xs = sym (+suc (length h) (length xs))

length-reverse : ∀{ℓ}{A : Set ℓ}(l : 𝕃 A) → length (reverse l) ≡ length l
length-reverse l = length-reverse-helper [] l

reverse-++h : ∀{ℓ}{A : Set ℓ}(l1 l2 : 𝕃 A) → reverse-helper l1 l2 ≡ reverse-helper [] l2 ++ l1
reverse-++h l1 [] = refl
reverse-++h l1 (x :: xs) rewrite reverse-++h (x :: l1) xs | reverse-++h (x :: []) xs | ++-assoc (reverse xs) (x :: []) l1 = refl

reverse-++ : ∀{ℓ}{A : Set ℓ}(l1 l2 : 𝕃 A) → reverse(l1 ++ l2) ≡ reverse(l2) ++ reverse(l1)
reverse-++ [] l2 rewrite ++[] (reverse l2) = refl
reverse-++ (x :: xs) l2 rewrite reverse-++h (x :: []) (xs ++ l2) | reverse-++ xs l2 | ++-assoc (reverse l2) (reverse xs) (x :: []) | sym (reverse-++h (x :: []) xs) = refl 

nreverse-++ : ∀{A : Set}(l1 l2 : 𝕃 A) → nreverse (l1 ++ l2) ≡ nreverse l2 ++ nreverse l1
nreverse-++ [] l2 rewrite ++[] (nreverse l2) = refl
nreverse-++ (x :: l1) l2 rewrite nreverse-++ l1 l2 | ++-assoc (nreverse l2) (nreverse l1) [ x ] = refl

=𝕃-refl : ∀{ℓ}{A : Set ℓ} → (eq : A → A → 𝔹) → (reflexive eq) → reflexive (=𝕃 eq)
=𝕃-refl eq rf {[]} = refl
=𝕃-refl eq rf {x :: l} rewrite rf{x} = =𝕃-refl eq rf {l}

=𝕃-trans : ∀{ℓ}{A : Set ℓ} → (eq : A → A → 𝔹) → transitive eq → transitive (=𝕃 eq)
=𝕃-trans eq tr {[]} {[]} {[]} u1 u2 = refl
=𝕃-trans eq tr {a :: l1} {b :: l2} {c :: l3} u1 u2
 rewrite tr (&&-elim1 u1) (&&-elim1 u2) | =𝕃-trans eq tr {l1}{l2}{l3} (&&-elim2 u1) (&&-elim2 u2) = refl

=𝕃-symm : ∀{ℓ}{A : Set ℓ} → (eq : A → A → 𝔹) → symmetric eq → symmetric (=𝕃 eq)
=𝕃-symm eq sm {[]} {[]} u = refl
=𝕃-symm eq sm {a :: l1} {b :: l2} u rewrite sm (&&-elim1 u) | =𝕃-symm eq sm {l1}{l2} (&&-elim2 u) = refl

=𝕃-equiv : ∀{ℓ}{A : Set ℓ} → (eq : A → A → 𝔹) → equivalence eq → equivalence (=𝕃 eq)
=𝕃-equiv eq ((rf , tr) , sm) =
  ((λ{a} → =𝕃-refl eq rf {a}) , (λ{a} → =𝕃-trans eq tr {a})) , λ{a} → =𝕃-symm eq sm {a}

=𝕃-computational-equality : ∀{ℓ}{A : Set ℓ} → (eq : A → A → 𝔹) →
                            computational-equality eq →
                            computational-equality (=𝕃 eq)
=𝕃-computational-equality eq ceq {[]} {[]} u = refl
=𝕃-computational-equality eq ceq {a :: l} {b :: l'} u
 rewrite ceq{a}{b} (&&-elim1 u) | =𝕃-computational-equality eq ceq {l}{l'} (&&-elim2 u) = refl

≡𝕃-from-= : ∀{ℓ}{A : Set ℓ}{l1 l2 : 𝕃 A} → (eq : A → A → 𝔹) → ((x y : A) → eq x y ≡ tt → x ≡ y) → =𝕃 eq l1 l2 ≡ tt → l1 ≡ l2
≡𝕃-from-={l1 = []}{[]} eq drop p = refl
≡𝕃-from-={l1 = x :: xs}{[]} eq drop ()
≡𝕃-from-={l1 = []}{y :: ys} eq drop ()
≡𝕃-from-={l1 = x :: xs}{y :: ys} eq drop p rewrite ≡𝕃-from-={l1 = xs} eq drop (&&-snd{eq x y}{=𝕃 eq xs ys} p) |  drop x y (&&-fst p) = refl 

=𝕃-from-≡ : ∀{ℓ}{A : Set ℓ}{l1 l2 : 𝕃 A} → (eq : A → A → 𝔹) → reflexive eq → l1 ≡ l2 → =𝕃 eq l1 l2 ≡ tt
=𝕃-from-≡{l2 = l} eq rf refl = =𝕃-refl eq rf {l}

multi++-assoc : ∀{ℓ}{A : Set ℓ} → (Ls : 𝕃 (𝕃 A)) → (l0 : 𝕃 A) → (foldr _++_ [] Ls) ++ l0 ≡ (foldr _++_ [] (Ls ++ [ l0 ]))
multi++-assoc [] l' rewrite ++[] l' = refl
multi++-assoc (l :: ls) l' rewrite ++-assoc l (foldr _++_ [] ls) l' | multi++-assoc ls l' = refl

concat-foldr : ∀{ℓ}{A : Set ℓ} → (ls : 𝕃 (𝕃 A)) → (l : 𝕃 A) → concat ls ++ l ≡ foldr _++_ l ls
concat-foldr [] l = refl
concat-foldr (l' :: ls) l rewrite ++-assoc l' (concat ls) l | concat-foldr ls l = refl

--concat-foldr (l' :: (l'' :: ls)) l rewrite ++-assoc l' (concat (l'' :: ls)) l | concat-foldr (l'' :: ls) l = refl

longer-trans : ∀{ℓ}{A : Set ℓ}(l1 l2 l3 : 𝕃 A) → 
                l1 longer l2 ≡ tt →
                l2 longer l3 ≡ tt →
                l1 longer l3 ≡ tt
longer-trans [] l2 l3 () q 
longer-trans (x :: l1) [] l3 p ()
longer-trans (x :: l1) (x₁ :: l2) [] p q = refl
longer-trans (x :: l1) (x₁ :: l2) (x₂ :: l3) p q = longer-trans l1 l2 l3 p q

length-longer : ∀{A : Set}{l1 l2 : 𝕃 A} →
                l1 longer l2 ≡ tt →
                length l1 > length l2 ≡ tt
length-longer {A} {x :: l1} {[]} u = refl
length-longer {A} {x :: l1} {x₁ :: l2} u = length-longer{A}{l1}{l2} u

length-longer-ff : ∀{A : Set}{l1 l2 : 𝕃 A} →
                l1 longer l2 ≡ ff →
                length l1 > length l2 ≡ ff
length-longer-ff {A} {[]} {[]} u = refl
length-longer-ff {A} {[]} {x :: l2} u = refl
length-longer-ff {A} {x :: l1} {x₁ :: l2} u = length-longer-ff{A}{l1}{l2} u

length-longer-list : ∀{A : Set}{l1 l2 : 𝕃 A} →
                     length (longer-list l1 l2) ≡ max (length l1) (length l2)
length-longer-list{A}{l1}{l2} with keep (l1 longer l2)
length-longer-list{A}{l1}{l2} | tt , eq rewrite eq | <-not->{length l2}{length l1} (length-longer{A}{l1}{l2} eq) = refl
length-longer-list{A}{l1}{l2} | ff , eq rewrite eq with <ff{length l2} (length-longer-ff{A}{l1}{l2} eq)
length-longer-list{A}{l1}{l2} | ff , eq | le with ||-elim{length l1 < length l2} le 
length-longer-list{A}{l1}{l2} | ff , eq | le | inj₁ i rewrite i = refl
length-longer-list{A}{l1}{l2} | ff , eq | le | inj₂ i rewrite =ℕ-<-ff{length l1} i rewrite =ℕ-to-≡{length l1} i = refl


filter-idem : ∀{ℓ}{A : Set ℓ}(p : A → 𝔹)(l : 𝕃 A) →
              (filter p (filter p l)) ≡ (filter p l)
filter-idem p [] = refl
filter-idem p (x :: l) with keep (p x)
filter-idem p (x :: l) | tt , p' rewrite p' | p' | filter-idem p l = refl
filter-idem p (x :: l) | ff , p' rewrite p' = filter-idem p l

length-filter : ∀{ℓ}{A : Set ℓ}(p : A → 𝔹)(l : 𝕃 A) → 
                length (filter p l) ≤ length l ≡ tt
length-filter p [] = refl
length-filter p (x :: l) with p x
length-filter p (x :: l) | tt = length-filter p l
length-filter p (x :: l) | ff = 
  ≤-trans{length (filter p l)} (length-filter p l) (≤-suc (length l))

filter-++ : ∀{ℓ}{A : Set ℓ}(p : A → 𝔹)(l1 l2 : 𝕃 A) → filter p (l1 ++ l2) ≡ filter p l1 ++ filter p l2
filter-++ p [] l2 = refl
filter-++ p (x :: l1) l2 with p x 
filter-++ p (x :: l1) l2 | tt rewrite (filter-++ p l1 l2) = refl
filter-++ p (x :: l1) l2 | ff rewrite (filter-++ p l1 l2) = refl

filter-commute : ∀{ℓ}{A : Set ℓ}(p q : A → 𝔹)(l : 𝕃 A) → filter p (filter q l) ≡ filter q (filter p l)
filter-commute {A = A} p q [] = refl
filter-commute {A = A} p q (x :: l) with keep (p x) | keep (q x) 
filter-commute {A = A} p q (x :: l) | tt , pp | tt , qq rewrite pp | qq | pp rewrite filter-commute p q l = refl
filter-commute {A = A} p q (x :: l) | tt , pp | ff , qq rewrite pp | qq = filter-commute p q l 
filter-commute {A = A} p q (x :: l) | ff , pp | tt , qq rewrite pp | qq | pp = filter-commute p q l
filter-commute {A = A} p q (x :: l) | ff , pp | ff , qq rewrite pp | qq = filter-commute p q l

remove-++ : ∀{ℓ}{A : Set ℓ}(eq : A → A → 𝔹)(a : A)(l1 l2 : 𝕃 A) → 
            remove eq a (l1 ++ l2) ≡ remove eq a l1 ++ remove eq a l2
remove-++ eq a l1 l2 = filter-++ (λ x → ~ (eq a x)) l1 l2

::-injective : ∀{ℓ}{A : Set ℓ}{x y : A}{xs ys : 𝕃 A} → 
               x :: xs ≡ y :: ys → x ≡ y ∧ xs ≡ ys
::-injective refl = refl , refl

concat-++ : ∀{ℓ}{A : Set ℓ}(ls1 ls2 : 𝕃 (𝕃 A)) → concat (ls1 ++ ls2) ≡ (concat ls1) ++ (concat ls2)
concat-++ [] ls2 = refl
concat-++ (l :: ls) ls2 rewrite concat-++ ls ls2 = sym (++-assoc l (concat ls) (concat ls2))

-- This holds as long as we have the equations p₁ and p₂.  We know
-- that these equations are consistant to adopt, because they are
-- equivalent up and an isomorphism, and hence, by univalence they are
-- consistent as equations.  The respective isomorphisms can be found
-- in products-thms.agda.
all-pred-append : ∀{X : Set}{f : X → Set}{l₁ l₂}
  → (p₁ : ∀{ℓ}{A : Set ℓ} → A ≡ (⊤ ∧ A))
  → (p₂ : ∀{ℓ}{A B C : Set ℓ} →  (A ∧ (B ∧ C)) ≡ ((A ∧ B) ∧ C))
  → all-pred f (l₁ ++ l₂) ≡ ((all-pred f l₁) ∧ (all-pred f l₂))
all-pred-append {l₁ = []} {l₂} p₁ p₂ = p₁
all-pred-append {X}{f}{x :: l₁} {l₂} p₁ p₂ rewrite all-pred-append {X}{f}{l₁ = l₁} {l₂} p₁ p₂ = p₂ 

all-pred-append2 : ∀{X : Set}{f : X → Set}{l1 l2 : 𝕃 X} → 
                   all-pred f (l1 ++ l2) →
                   (all-pred f l1) ∧ (all-pred f l2)
all-pred-append2 {X} {f} {[]} {l2} u = triv , u
all-pred-append2 {X} {f} {x :: l1} {l2} (u1 , u2) with all-pred-append2{X}{f}{l1}{l2} u2 
all-pred-append2 {X} {f} {x :: l1} {l2} (u1 , u2) | d1 , d2 = (u1 , d1) , d2

all-pred-append3 : ∀{X : Set}{f : X → Set}{l1 l2 : 𝕃 X} → 
                   all-pred f l1 →
                   all-pred f l2 → 
                   all-pred f (l1 ++ l2)
all-pred-append3 {X} {f} {[]} {l2} p1 p2 = p2
all-pred-append3 {X} {f} {x :: l1} {l2} (q , p1) p2 = q , all-pred-append3 p1 p2

map-proj-⊎₁ : ∀{ℓ ℓ'}{A : Set ℓ}{B : Set ℓ'} → (l : 𝕃 A) → 
                proj-⊎₁ {A = A}{B} (map inj₁ l) ≡ l
map-proj-⊎₁ [] = refl
map-proj-⊎₁ {A = A}{B} (x :: l) rewrite map-proj-⊎₁ {A = A}{B} l = refl

map-proj-⊎₂ : ∀{ℓ ℓ'}{A : Set ℓ}{B : Set ℓ'} → (l : 𝕃 B) → 
                proj-⊎₂ {A = A}{B} (map inj₂ l) ≡ l
map-proj-⊎₂ [] = refl
map-proj-⊎₂ {A = A}{B} (x :: l) rewrite map-proj-⊎₂ {A = A}{B} l = refl

map-proj-⊎₂-[] : ∀{ℓ ℓ'}{A : Set ℓ}{B : Set ℓ'} → (l : 𝕃 A) → 
                  proj-⊎₂ {A = A}{B} (map inj₁ l) ≡ []
map-proj-⊎₂-[] [] = refl
map-proj-⊎₂-[] {A = A}{B} (x :: l) rewrite map-proj-⊎₂-[] {A = A}{B} l = refl

map-proj-⊎₁-[] : ∀{ℓ ℓ'}{A : Set ℓ}{B : Set ℓ'} → (l : 𝕃 B) → 
                  proj-⊎₁ {A = A}{B} (map inj₂ l) ≡ []
map-proj-⊎₁-[] [] = refl
map-proj-⊎₁-[] {A = A}{B} (x :: l) rewrite map-proj-⊎₁-[] {A = A}{B} l = refl

is-empty-++ : ∀{ℓ}{A : Set ℓ}(l1 l2 : 𝕃 A) → is-empty (l1 ++ l2) ≡ is-empty l1 && is-empty l2
is-empty-++ [] l2 = refl
is-empty-++ (x :: l1) l2 = refl

is-empty-ff-length : ∀{ℓ}{A : Set ℓ}(l : 𝕃 A) → is-empty l ≡ ff → length l =ℕ 0 ≡ ff
is-empty-ff-length [] ()
is-empty-ff-length (x :: l) p = refl

list-all-append : ∀{ℓ}{A : Set ℓ}(p : A → 𝔹)(l l' : 𝕃 A) →
                  list-all p (l ++ l') ≡ list-all p l && list-all p l'
list-all-append p [] l' = refl
list-all-append p (x :: l) l' rewrite list-all-append p l l' | &&-assoc (p x) (list-all p l) (list-all p l') = refl

length-init : ∀ {A : Set}(x : A)(xs : 𝕃 A) →
              length (init (x :: xs) refl) ≡ length xs
length-init x [] = refl
length-init x (x₁ :: []) = refl
length-init x (x₁ :: x₂ :: xs) rewrite length-init x₂ xs = refl

list-all-filter : ∀{A : Set}{p q : A → 𝔹}(l : 𝕃 A) →
                   (∀ (a : A) → (p a) ≡ ff → (q a) ≡ tt) →
                   list-all q (filter p l) ≡ tt →
                   list-all q l ≡ tt
list-all-filter [] sub al = refl
list-all-filter{p = p} (x :: l) sub al with keep (p x)
list-all-filter{q = q} (x :: l) sub al | tt , r rewrite r with &&-elim{q x} al
list-all-filter (x :: l) sub al | tt , r | al1 , al2 rewrite al1 = list-all-filter l sub al2
list-all-filter (x :: l) sub al | ff , r rewrite r | (sub x r) = list-all-filter l sub al

list-all-sub : ∀{A : Set}{p q : A → 𝔹}(l : 𝕃 A) →
               (∀ (a : A) → (p a) ≡ tt → (q a) ≡ tt) →
               list-all p l ≡ tt →
               list-all q l ≡ tt
list-all-sub [] sub u = refl
list-all-sub {p = p}(x :: l) sub u with keep (p x)
list-all-sub {p = p} (x :: l) sub u | tt , r rewrite (sub x r) = list-all-sub l sub (&&-elim2{p x} u)
list-all-sub (x :: l) sub u | ff , r rewrite r with u
list-all-sub (x :: l) sub u | ff , r | ()               

list-all-&& : ∀{A : Set}{p q : A → 𝔹}(l : 𝕃 A) →
               list-all p l ≡ tt →
               list-all q l ≡ tt → 
               list-all (λ x → p x && q x) l ≡ tt
list-all-&& [] u v = refl
list-all-&&{p = p}{q} (x :: l) u v =
  &&-intro (&&-intro{p x} (&&-elim1 u) (&&-elim1 v))
           (list-all-&& l (&&-elim2 u) (&&-elim2 v))

lengthSplitAt : ∀{A : Set}(n : ℕ)(l pre suff : 𝕃 A) →
                splitAt n l ≡ (pre , suff) →
                length l ≡ length pre + length suff
lengthSplitAt zero [] pre suff u with ,inj u
lengthSplitAt zero [] pre suff u | (u1 , u2) rewrite sym u1 | sym u2 = refl
lengthSplitAt zero (x :: l) pre suff u with ,inj u
lengthSplitAt zero (x :: l) pre suff u | (u1 , u2) rewrite sym u2 | sym u1 = refl
lengthSplitAt (suc n) [] pre suff u with ,inj u
lengthSplitAt (suc n) [] pre suff u | (u1 , u2) rewrite sym u1 | sym u2 = refl
lengthSplitAt (suc n) (x :: l) pre suff u with keep (splitAt n l) 
lengthSplitAt (suc n) (x :: l) pre suff u | ((pre' , suff') , p) rewrite p | lengthSplitAt n l pre' suff' p with ,inj u 
lengthSplitAt (suc n) (x :: l) pre suff u | ((pre' , suff') , p) | (u1 , u2) rewrite sym u1 | sym u2 = refl

isSublist-refl : ∀{A : Set}{eq : A → A → 𝔹} → 
                 reflexive eq → {l : 𝕃 A} →
                 isSublist l l eq ≡ tt
isSublist-refl r {[]} = refl
isSublist-refl{A}{eq} r {x :: l} with isSublist-refl{A}{eq} r {l}
isSublist-refl{A}{eq} r {x :: l} | p rewrite r {x} = list-all-sub l (λ a u → ||-intro2{eq a x} u) p

sublist-refl : ∀{A : Set}{l : 𝕃 A} → sublist l l
sublist-refl p = p

list-in-++1 : ∀{A : Set}{x : A}{l1 l2 : 𝕃 A} →
              list-in x l1 →
              list-in x (l1 ++ l2)
list-in-++1 {A} {x} {y :: l1} {l2} (inj₁ r) = inj₁ r
list-in-++1 {A} {x} {y :: l1} {l2} (inj₂ p) = inj₂ (list-in-++1 p)

list-in-++ : ∀{A : Set}{x : A}{l1 l2 : 𝕃 A} →
              list-in x (l1 ++ l2) → 
              list-in x l1 ∨ list-in x l2
list-in-++ {A} {x} {[]} {l2} p = inj₂ p
list-in-++ {A} {x} {y :: l1} {l2} (inj₁ p) = inj₁ (inj₁ p)
list-in-++ {A} {x} {y :: l1} {l2} (inj₂ p) with list-in-++{l1 = l1} p 
list-in-++ {A} {x} {y :: l1} {l2} (inj₂ p) | inj₁ q = inj₁ (inj₂ q)
list-in-++ {A} {x} {y :: l1} {l2} (inj₂ p) | inj₂ q = inj₂ q

sublist-++1 : ∀{A : Set}{l1 l2 l : 𝕃 A} →
             sublist (l1 ++ l2) l →
             sublist l1 l 
sublist-++1{A}{l1}{l2}{l} S {x} p = S (list-in-++1 p)

list-in-++2 : ∀{A : Set}{x : A}{l1 l2 : 𝕃 A} →
              list-in x l2 →
              list-in x (l1 ++ l2)
list-in-++2 {A} {x} {[]} {l2} p = p
list-in-++2 {A} {x} {y :: l1} {l2} p = inj₂ (list-in-++2 p)

sublist-++2 : ∀{A : Set}{l1 l2 l : 𝕃 A} →
             sublist (l1 ++ l2) l →
             sublist l2 l 
sublist-++2{A}{l1}{l2}{l} S {x} p = S (list-in-++2 p)

list-member-sub : ∀{A : Set}{eq : A → A → 𝔹}{a : A}{l1 l2 : 𝕃 A} →
                  computational-equality eq → 
                  list-member eq a l1 ≡ tt →
                  isSublist l1 l2 eq ≡ tt → 
                  list-member eq a l2 ≡ tt
list-member-sub {eq = eq}{a}{x :: l1}{l2} e mem sub with ||-elim{eq a x} mem | &&-elim{list-member eq x l2} sub 
list-member-sub {eq = _} {_} {x :: l1} e mem sub | inj₁ p | u1 , u2 rewrite e p = u1
list-member-sub {eq = _} {a} {x :: l1} {l2} e mem sub | inj₂ p | u1 , u2 = list-member-sub{a = a}{l1}{l2} e p u2

list-member-sub-ff : ∀{A : Set}{eq : A → A → 𝔹}{a : A}{l1 l2 : 𝕃 A} →
                     computational-equality eq → 
                     isSublist l1 l2 eq ≡ tt → 
                     list-member eq a l2 ≡ ff →
                     list-member eq a l1 ≡ ff
list-member-sub-ff{A}{eq}{a}{l1}{l2} ceq sub =
  contrapos2{list-member eq a l1}{list-member eq a l2} λ m → list-member-sub{a = a}{l1}{l2} ceq m sub
  

isSublist-++1 : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 : 𝕃 A} →
                reflexive eq → 
                isSublist l1 (l1 ++ l2) eq ≡ tt
isSublist-++1 {A} {eq} {[]} {l2} _ = refl
isSublist-++1 {A} {eq} {x :: l1} {l2} r with isSublist-++1{A}{eq}{l1}{l2} r
isSublist-++1 {A} {eq} {x :: l1} {l2} r | ih rewrite r {x} =
  list-all-sub{p = λ a → list-member eq a (l1 ++ l2)} l1 (λ a u → ||-intro2 u) ih

isSublist-++2 : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 l2' : 𝕃 A} →
                reflexive eq →
                isSublist l2 l2' eq ≡ tt → 
                isSublist l2 (l1 ++ l2') eq ≡ tt
isSublist-++2 {A} {eq} {[]} {l2} r p = p
isSublist-++2 {A} {eq} {x :: l1} {l2} {l2'} r p with isSublist-++2{A}{eq}{l1}{l2}{l2'} r p
isSublist-++2 {A} {eq} {x :: l1} {l2} {l2'} r p | ih = 
 list-all-sub{p = λ a → list-member eq a (l1 ++ l2')} l2 (λ a u → ||-intro2 u) ih

isSublist-++2a : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 : 𝕃 A} →
                 reflexive eq → 
                 isSublist l2 (l1 ++ l2) eq ≡ tt
isSublist-++2a{A}{eq}{l1}{l2} r = isSublist-++2{A}{eq}{l1}{l2}{l2} r (isSublist-refl{eq = eq} r {l2})

isSublist-++-cong : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 l3 : 𝕃 A} →
                    reflexive eq → 
                    isSublist l2 l3 eq ≡ tt → 
                    isSublist (l1 ++ l2) (l1 ++ l3) eq ≡ tt
isSublist-++-cong {A} {eq} {[]} {l2} r p = p
isSublist-++-cong {A} {eq} {x :: l1} {l2} {l3} r p with isSublist-++-cong{A}{eq}{l1}{l2}{l3} r p 
isSublist-++-cong {A} {eq} {x :: l1} {l2} {l3} r p | u rewrite r {x} =
  list-all-sub{A}{λ a → list-member eq a (l1 ++ l3)} (l1 ++ l2) (λ a u → ||-intro2 u) u

isSublist-++-merge : ∀{A : Set}{eq : A → A → 𝔹}{l1 l1' l2 l2' : 𝕃 A} →
                      computational-equality eq → 
                      reflexive eq → 
                      isSublist l1 l1' eq ≡ tt →
                      isSublist l2 l2' eq ≡ tt →                       
                      isSublist (l1 ++ l2) (l1' ++ l2') eq ≡ tt
isSublist-++-merge{eq = eq} {[]} {l1'}{l2}{l2'} _ r s1 s2 = isSublist-++2{eq = eq}{l1 = l1'}{l2 = l2}{l2'} r s2
isSublist-++-merge{eq = eq} {x :: l1} {l1'} ceq r s1 s2 with &&-elim {list-member eq x l1'} s1
isSublist-++-merge{eq = eq} {x :: l1} {l1'}{l2}{l2'} ceq r s1 s2 | s1a , s1b
  rewrite isSublist-++-merge{eq = eq}{l1}{l1'}{l2}{l2'} ceq r s1b s2 |
          list-member-sub{eq = eq}{x}{l1'}{l1' ++ l2'} ceq s1a (isSublist-++1 {eq = eq} {l1'} {l2'} r) = refl

isSublist-++3 : ∀{A : Set}{eq : A → A → 𝔹}{l1 l1' l2 : 𝕃 A} →
                computational-equality eq → 
                reflexive eq →
                isSublist l1 l1' eq ≡ tt → 
                isSublist l1 (l1' ++ l2) eq ≡ tt
isSublist-++3{A}{eq}{l1}{l1'}{l2} ceq rf sb rewrite sym (++[] l1) = 
 isSublist-++-merge{A}{eq}{l1}{l1'}{[]}{l2} ceq rf h refl
 where h : isSublist l1 l1' eq ≡ tt
       h rewrite ++[] l1 = sb

isSublist-trans : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 l3 : 𝕃 A} →
                  computational-equality eq → 
                  isSublist l1 l2 eq ≡ tt →
                  isSublist l2 l3 eq ≡ tt →
                  isSublist l1 l3 eq ≡ tt
isSublist-trans {eq = eq} {[]} {l2} {l3} _ s12 s23 = refl
isSublist-trans {eq = eq} {x :: l1} {l2} {l3} ceq s12 s23 with &&-elim {list-member eq x l2} s12
isSublist-trans {eq = eq} {x :: l1} {l2} {l3} ceq s12 s23 | p1 , p2
  rewrite list-member-sub{eq = eq}{x}{l2}{l3} ceq p1 s23 = isSublist-trans{eq = eq}{l1}{l2}{l3} ceq p2 s23

isSublist-++1l : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 l3 : 𝕃 A} →
                 isSublist (l1 ++ l2) l3 eq ≡ tt → 
                 isSublist l1 l3 eq ≡ tt
isSublist-++1l {A} {eq} {[]} {l2} {l3} s = refl
isSublist-++1l {A} {eq} {x :: l1} {l2} {l3} s with &&-elim{list-member eq x l3} s
isSublist-++1l {A} {eq} {x :: l1} {l2} {l3} s | s1 , s2 = &&-intro{list-member eq x l3} s1 (isSublist-++1l{A}{eq}{l1}{l2}{l3} s2)

isSublist-++2l : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 l3 : 𝕃 A} →
                 isSublist (l1 ++ l2) l3 eq ≡ tt → 
                 isSublist l2 l3 eq ≡ tt
isSublist-++2l {A} {eq} {[]} {l2} {l3} s = s
isSublist-++2l {A} {eq} {x :: l1} {l2} {l3} s with &&-elim{list-member eq x l3} s
isSublist-++2l {A} {eq} {x :: l1} {l2} {l3} s | s1 , s2 = isSublist-++2l{A}{eq}{l1}{l2}{l3} s2

isSublist-++il : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 l3 : 𝕃 A} →
                 isSublist l1 l3 eq ≡ tt → 
                 isSublist l2 l3 eq ≡ tt → 
                 isSublist (l1 ++ l2) l3 eq ≡ tt
isSublist-++il {A} {eq} {[]} {l2} {l3} s1 s2 = s2
isSublist-++il {A} {eq} {x :: l1} {l2} {l3} s1 s2 with &&-elim{list-member eq x l3} s1 
isSublist-++il {A} {eq} {x :: l1} {l2} {l3} s1 s2 | p1 , p2 =
  &&-intro {list-member eq x l3} p1 (isSublist-++il{eq = eq}{l1}{l2}{l3} p2 s2)

isSublist-++-commute : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 : 𝕃 A} →
                       reflexive eq → 
                       isSublist (l1 ++ l2) (l2 ++ l1) eq ≡ tt
isSublist-++-commute{A}{eq}{l1}{l2} rf =
  isSublist-++il{A}{eq}{l1}{l2}{l2 ++ l1} (isSublist-++2a{A}{eq}{l2}{l1} rf) (isSublist-++1{A}{eq}{l2}{l1} rf)

isSublist-remove : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 : 𝕃 A}{a : A} →
                  symmetric eq →                  
                  isSublist (remove eq a l1) l2 eq ≡ tt →
                  isSublist l1 (a :: l2) eq ≡ tt
isSublist-remove {l1 = []} sm sl = refl
isSublist-remove {eq = eq}{x :: l1}{l2}{a} sm sl with keep (eq x a)
isSublist-remove {eq = eq}{x :: l1}{l2}{a} sm sl | tt , p rewrite p | sm p =
  isSublist-remove{eq = eq}{l1}{l2} sm sl
isSublist-remove {eq = eq}{x :: l1}{l2}{a} sm sl | ff , p rewrite p | ~symmetric eq sm p = 
 &&-intro (&&-elim1{list-member eq x l2} sl) (isSublist-remove{l1 = l1}{l2} sm (&&-elim2{list-member eq x l2} sl))

isSublist-remove1 : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 : 𝕃 A}{a : A} →
                  symmetric eq →                  
                  isSublist l1 (a :: l2) eq ≡ tt →
                  isSublist (remove eq a l1) l2 eq ≡ tt 
isSublist-remove1 {A} {eq} {[]} {l2} {a} sm sb = refl
isSublist-remove1 {A} {eq} {x :: l1} {l2} {a} sm sb with keep (eq a x)
isSublist-remove1 {A} {eq} {x :: l1} {l2} {a} sm sb | tt , q rewrite q | sm q = isSublist-remove1{A}{eq}{l1}{l2}{a} sm sb
isSublist-remove1 {A} {eq} {x :: l1} {l2} {a} sm sb | ff , q rewrite q | ~symmetric eq sm q rewrite &&-elim1{list-member eq x l2} sb =
  isSublist-remove1{A}{eq}{l1}{l2}{a} sm (&&-elim2 sb)

isSublist-remove2 : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 : 𝕃 A}{a : A} →
                   symmetric eq →                  
                   isSublist l1 l2 eq ≡ tt →
                   isSublist (remove eq a l1) l2 eq ≡ tt
isSublist-remove2 {A} {eq} {[]} {l2} sm sub = refl
isSublist-remove2 {A} {eq} {x :: l1} {l2}{a} sm sub with keep (eq a x)
isSublist-remove2 {A} {eq} {x :: l1} {l2}{a} sm sub | tt , u rewrite u = isSublist-remove2{A}{eq}{l1}{l2}{a} sm (&&-elim2 sub)
isSublist-remove2 {A} {eq} {x :: l1} {l2}{a} sm sub | ff , u rewrite u = 
  &&-intro {list-member eq x l2} (&&-elim1 sub) (isSublist-remove2 {A} {eq} {l1} {l2} {a} sm (&&-elim2 sub))

remove-not-member1 : ∀{A : Set}{eq : A → A → 𝔹}{l : 𝕃 A}{a : A} →
                    symmetric eq → 
                    computational-equality eq → 
                    list-member eq a l ≡ ff →
                    remove eq a l ≡ l
remove-not-member1 {A} {eq} {[]} {a} _ _ p = refl
remove-not-member1 {A} {eq} {y :: l} {a} seq ceq p with eq a y 
remove-not-member1 {A} {eq} {y :: l} {a} seq ceq () | tt
remove-not-member1 {A} {eq} {y :: l} {a} seq ceq p | ff rewrite remove-not-member1{A}{eq}{l}{a} seq ceq p = refl

remove-not-member : ∀{A : Set}{eq : A → A → 𝔹}{l : 𝕃 A}{a x : A} →
                    symmetric eq → 
                    computational-equality eq → 
                    eq a x ≡ ff →
                    list-member eq x (remove eq a l) ≡ list-member eq x l
remove-not-member {A} {eq} {[]} {a} {x} _ _ p = refl
remove-not-member {A} {eq} {y :: l} {a} {x} seq ceq p with keep (eq a y)
remove-not-member {A} {eq} {y :: l} {a} {x} seq ceq p | tt , p'
  rewrite p' | remove-not-member{A}{eq}{l}{a}{x} seq ceq p with ceq{a} p'
remove-not-member {A} {eq} {y :: l} {a} {x} seq ceq p | tt , p' | refl rewrite ~symmetric eq seq p = refl
remove-not-member {A} {eq} {y :: l} {a} {x} seq ceq p | ff , p'
  rewrite p' | remove-not-member{A}{eq}{l}{a}{x} seq ceq p with ceq{a}
remove-not-member {A} {eq} {y :: l} {a} {x} seq ceq p | ff , p' | u = refl

isSublist-remove-both : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 : 𝕃 A}{a : A} →
                  symmetric eq → 
                  computational-equality eq → 
                  isSublist l1 l2 eq ≡ tt → 
                  isSublist (remove eq a l1) (remove eq a l2) eq ≡ tt 
isSublist-remove-both {A} {eq} {[]} {l2} {a} _ _ sl = refl
isSublist-remove-both {A} {eq} {x :: l1} {l2} {a} seq ceq sl with keep (eq a x) 
isSublist-remove-both {A} {eq} {x :: l1} {l2} {a} seq ceq sl | tt , eq' rewrite eq' = 
  isSublist-remove-both{eq = eq}{l1}{l2}{a} seq ceq (&&-elim2{list-member eq x l2} sl)
isSublist-remove-both {A} {eq} {x :: l1} {l2} {a} seq ceq sl | ff , eq' rewrite eq' =
  &&-intro {list-member eq x (remove eq a l2)} h
    (isSublist-remove-both{A}{eq}{l1}{l2}{a} seq ceq (&&-elim2{list-member eq x l2} sl))
  where h : list-member eq x (remove eq a l2) ≡ tt
        h rewrite remove-not-member{eq = eq}{l2}{a}{x} seq ceq eq' = &&-elim1{list-member eq x l2} sl

list-member-list-all-ff : ∀{A : Set}{eq : A → A → 𝔹}{z : A}{l : 𝕃 A} → 
                           list-all (λ x → ~ (eq z x)) l ≡ tt →
                           list-member eq z l ≡ ff
list-member-list-all-ff {l = []} p = refl
list-member-list-all-ff {eq = eq}{z}{x :: l} p with eq z x
list-member-list-all-ff {eq = _} {_} {x :: l} p | ff = list-member-list-all-ff{l = l} p

list-member-list-all-ff2 : ∀{A : Set}{eq : A → A → 𝔹}{z : A}{l : 𝕃 A} → 
                           list-member eq z l ≡ ff → 
                           list-all (λ x → ~ (eq z x)) l ≡ tt
list-member-list-all-ff2 {A} {eq} {z} {[]} u = refl
list-member-list-all-ff2 {A} {eq} {z} {x :: l} u with eq z x 
list-member-list-all-ff2 {A} {eq} {z} {x :: l} u | ff = list-member-list-all-ff2 {l = l} u

list-in-remove : ∀{A : Set}{eq : A → A → 𝔹}{x y : A}{l : 𝕃 A} →
                  computational-equality eq →
                  reflexive eq →                   
                  eq x y ≡ ff → 
                  list-in x l →
                  list-in x (remove eq y l)
list-in-remove {eq = eq}{x}{y}{z :: l} ceq rf e i with keep (eq y z)
list-in-remove {eq = eq}{x}{y}{z :: l} ceq rf e i | tt , p rewrite p with keep (eq x z) 
list-in-remove {eq = eq}{x}{y}{z :: l} ceq rf e i | tt , p | tt , q rewrite ceq p | ceq q | rf{z} with e
list-in-remove {eq = eq}{x}{y}{z :: l} ceq rf e i | tt , p | tt , q | ()
list-in-remove {eq = eq}{x}{y}{z :: l} ceq rf e (inj₁ i) | tt , p | ff , q rewrite i | rf{z} with q 
list-in-remove {eq = eq}{x}{y}{z :: l} ceq rf e (inj₁ i) | tt , p | ff , q | () 
list-in-remove {eq = eq}{x}{y}{z :: l} ceq rf e (inj₂ i) | tt , p | ff , q = list-in-remove ceq rf e i
list-in-remove {eq = eq}{x}{y}{z :: l} ceq rf e (inj₁ i) | ff , p rewrite p = inj₁ i
list-in-remove {eq = eq}{x}{y}{z :: l} ceq rf e (inj₂ i) | ff , p rewrite p = inj₂ (list-in-remove ceq rf e i)

sublist-remove : ∀{A : Set}{eq : A → A → 𝔹}{l1 l2 : 𝕃 A}{a : A} →
                  computational-equality eq →
                  reflexive eq →
                  sublist (remove eq a l1) l2 →
                  sublist l1 (a :: l2)
sublist-remove {l1 = []} _ _ S ()
sublist-remove {eq = eq}{x :: l1}{a = a} ceq rf S p with keep (eq a x)
sublist-remove {eq = eq}{l1 = x :: l1}{a = a} ceq rf S p | tt , q rewrite ceq q with p 
sublist-remove {eq = eq}{l1 = x :: l1}{a = a} ceq rf S p | tt , q | inj₁ p' = inj₁ p'
sublist-remove {eq = eq}{l1 = x :: l1}{a = a} ceq rf S {y} p | tt , q | inj₂ p'  with keep (eq y a) 
sublist-remove {eq = eq}{l1 = x :: l1}{a = a} ceq rf S {y} p | tt , q | inj₂ p' | tt , w rewrite ceq q | ceq w = inj₁ (ceq (rf{x}))
sublist-remove {eq = eq}{l1 = x :: l1}{a = a} ceq rf S {y} p | tt , q | inj₂ p' | ff , w rewrite rf{x} | ceq q =
  inj₂ (S (list-in-remove{eq = eq} ceq rf w p'))
sublist-remove {eq = eq}{l1 = x :: l1}{a = a} ceq rf S (inj₁ p) | ff , q rewrite p | q  = inj₂ (S (inj₁ refl))
sublist-remove {eq = eq}{l1 = x :: l1}{a = a} ceq rf S {y} (inj₂ p) | ff , q rewrite q = sublist-remove ceq rf (λ p → S (inj₂ p)) p

list-in-remove2 : ∀{A : Set}{eq : A → A → 𝔹}{x y : A}{l : 𝕃 A} →
                  list-in x (remove eq y l) →
                  eq y x ≡ ff 
list-in-remove2 {eq = eq}{x}{y}{z :: l} i with keep (eq y z)
list-in-remove2 {eq = eq}{x}{y}{z :: l} i | tt , p rewrite p = list-in-remove2{eq = eq}{l = l} i
list-in-remove2 {eq = eq}{x}{y}{z :: l} i | ff , p rewrite p with i
list-in-remove2 {eq = eq}{x}{y}{z :: l} i | ff , p | inj₁ refl = p
list-in-remove2 {eq = eq}{x}{y}{z :: l} i | ff , p | inj₂ u = list-in-remove2{eq = eq}{l = l} u

list-in-remove3 : ∀{A : Set}{eq : A → A → 𝔹}{x y : A}{l : 𝕃 A} →
                  computational-equality eq →
                  list-in x (remove eq y l) →
                  list-in x l
list-in-remove3 {A} {eq} {x} {y} {z :: l} ceq L with keep (eq x z)
list-in-remove3 {A} {eq} {x} {y} {z :: l} ceq L | tt , p = inj₁ (ceq p)
list-in-remove3 {A} {eq} {x} {y} {z :: l} ceq L | ff , p with eq y z
list-in-remove3 {A} {eq} {x} {y} {z :: l} ceq L | ff , p | tt = inj₂ (list-in-remove3 ceq L)
list-in-remove3 {A} {eq} {x} {y} {z :: l} ceq L | ff , p | ff with L
list-in-remove3 {A} {eq} {x} {y} {z :: l} ceq L | ff , p | ff | inj₁ r = inj₁ r
list-in-remove3 {A} {eq} {x} {y} {z :: l} ceq L | ff , p | ff | inj₂ r = inj₂ (list-in-remove3 ceq r)

fst-diagonal : ∀{A : Set}{xs : 𝕃 A} → map fst (diagonal xs) ≡ xs
fst-diagonal {A} {[]} = refl
fst-diagonal {A} {x :: xs} rewrite fst-diagonal{A}{xs} = refl

snd-diagonal : ∀{A : Set}{xs : 𝕃 A} → map snd (diagonal xs) ≡ xs
snd-diagonal {A} {[]} = refl
snd-diagonal {A} {x :: xs} rewrite snd-diagonal{A}{xs} = refl

++-different : ∀{A : Set}{l1 l2 : 𝕃 A}{a1 a2 : A}{x : 𝕃 A} →
               a1 ≢ a2 → 
               l1 ++ a1 :: x ≢ l2 ++ a2 :: x
++-different {A} {l1} {l2} {a1} {a2} {x} neq eq with cong length eq
++-different {A} {l1} {l2} {a1} {a2} {x} neq eq | u rewrite length-++ l1 (a1 :: x) | length-++ l2 (a2 :: x) =
 h l1 l2 (+inj2 u) eq 
 where h : ∀(l1 l2 : 𝕃 A) → length l1 ≡ length l2 → l1 ++ a1 :: x ≡ l2 ++ a2 :: x → ⊥
       h [] [] leq refl = neq refl
       h (b1 :: l1) (b2 :: l2) leq eq = h l1 l2 (suc-inj leq) (snd (::-injective eq))

Suffix-:: : ∀{A : Set}{a : A}{x y : 𝕃 A} →
            Suffix x y →
            Suffix x (a :: y)
Suffix-::{A}{a}{x}{y} (z , refl) = a :: z , refl

Suffix-::-ff : ∀{A : Set}{a : A}{x : 𝕃 A} →
            ¬ Suffix (a :: x) x 
Suffix-::-ff{A}{a}{x} (y , u) = invert++2{A}{a}{x}{y} (sym u)

Suffix-refl : ∀{A : Set}{x : 𝕃 A} →
              Suffix x x
Suffix-refl {A} {x} = [] , refl

Suffix-different : ∀{A : Set}{x z : 𝕃 A}{a1 a2 : A} →
                   a1 ≢ a2 → 
                   Suffix (a1 :: x) z →
                   Suffix (a2 :: x) z → 
                   ⊥{lzero} 
Suffix-different{A}{x}{z}{a1}{a2} neq (s1 , seq1) (s2 , seq2) rewrite sym seq1 =
 ++-different {A} {s2} {s1} {a2} {a1} {x} (λ u → neq (sym u)) seq2

Suffix-length : ∀{A : Set}{x y : 𝕃 A} →
                Suffix x y → length x ≤ length y ≡ tt
Suffix-length{A}{x}{y} (z , p) rewrite sym p | length-++ z x = ≤+2 (length z) (length x)

all-pred-sub : ∀{A : Set}{P Q : A → Set}(l : 𝕃 A) →
               (∀ (a : A) → (P a) → (Q a)) →
               all-pred P l →
               all-pred Q l 
all-pred-sub {A} {P} {Q} [] pq ll = ll
all-pred-sub {A} {P} {Q} (x :: l) pq (u , ll) = pq x u , all-pred-sub{A}{P}{Q} l pq ll

open Monoid

foldr-monoid : ∀{A : Set} 
               {_∘_ : A → A → A} 
               {n : A}
               {l1 l2 : 𝕃 A} →
               Monoid _∘_ n → 
               foldr _∘_ n (l1 ++ l2) ≡ ((foldr _∘_ n l1) ∘ (foldr _∘_ n l2))
foldr-monoid {A} {_∘_} {n} {[]} {l2} m rewrite lunit m {foldr _∘_ n l2} = refl
foldr-monoid {A} {_∘_} {n} {x :: l1} {l2} m
 rewrite foldr-monoid{A}{_∘_}{n}{l1}{l2} m | assoc m {x}{foldr _∘_ n l1}{foldr _∘_ n l2} = refl