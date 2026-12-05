# Bezwarunkowe domknięcie włókna 3721

Dla \(d=-1,-71\) rozważmy krzywą \(E_d:y^2=x(x-3600d)(x-3721d)\). Poza trzema punktami z \(y=0\) model dla \(d=-1\) ma dokładnie cztery punkty afiniczne, \((3660,\pm442860)\) i \((-3660,\pm3660)\). Dla \(d=-71\) wszystkie punkty afiniczne mają \(y=0\). Domknięcie rzutowe każdej krzywej dodaje \([0:1:0]\). Twierdzenie o punktach, dwa testy na okręgu i zastosowanie do planszy znajdują się w [module końcowym](../lean/MagicSquareResearch/Circle3721Endpoint.lean).

## Wybór krzywej do zejścia

Bezpośrednie 2-zejście na krzywych \(E_d\) pozostawia dodatkowe klasy. Zamiast rozstrzygać każdą z nich oddzielnie, przesuńmy początek do pierwiastka \(3721d\) i zastosujmy 2-izogenię. Przy \(u=x-3721d\) mamy
\[
 y^2=u(u+121d)(u+3721d),\qquad X=\left(\frac{y}{2u}\right)^2,\quad
 Y=\frac{y(u^2-450241d^2)}{8u^2},\qquad
 Y^2=X(X-1296d)(X-625d).
\]
Przy \(y\ne0\) zachodzi \(u\ne0\) i \(X>0\). Obie pozostałe różnice po prawej są dodatnie, więc także \(Y\ne0\). Na docelowej krzywej jedyne możliwe niezerowe rzędne wymagają \(d=-1,\ X=\pm900\). Dodatniość wybiera \(X=900\). Powrót daje \(u(x-3660)(x+3660)=0\), co rozstrzyga oba pierwotne skręty. [Wzory i przypadki brzegowe](../lean/MagicSquareResearch/Circle3721Base.lean)

## Klasy i zakończenie

Dla punktu na górnej składowej docelowej krzywej zapiszmy \(X=m/n\) w najniższych wyrazach z \(n>0\). Równanie moniczne wymusza \(n=Q^2\). Istnieją dodatnie bezkwadratowe \(k,j,l\) oraz całkowite \(R,S,T\) spełniające
\[
 m=kR^2,\qquad m-1296dn=jS^2,\qquad m-625dn=lT^2 .
\]
Iloczyn \(kjl\) jest kwadratem. Kolejne parametry dzielą odpowiednio \(810000d^2,\ 869616d^2,\ 419375d^2\). [Współrzędne całkowite](../lean/MagicSquareResearch/Circle3721Coordinates.lean)

| \(d\) | Moduły wystarczające do sita | Dopuszczalne \((k,j,l)\) |
|---:|:---|:---|
| \(-1\) | \(32,9,25\) | \((1,1,1),(1,61,61)\) |
| \(-71\) | \(64,9,25,11\) i dwie warstwy przy 71 | \((1,1,1),(1,71,71)\) |

Dla małych modułów dowód uwzględnia zarówno odwracalny mianownik, jak i pierwotną kartę, na której mianownik jest nieodwracalny. Przy 71 dla \(71\nmid m\) trzy klasy muszą być jednostkami o wspólnej klasie kwadratowej. Przy \(71\mid m\) liczba \(Q\) jest jednostką modulo 71. Zapisujemy \(m=71M\) i testujemy \(v=M/Q^2\bmod71\). Dla przesunięć \(b=0,1296,625\) i współczynników \(c=k,j,l\), jeżeli \(71\nmid c\), odpowiadający mu pierwiastek jest podzielny przez 71, więc \(v+b=0\). Jeżeli \(71\mid c\), to \((v+b)(c/71)\) jest kwadratem w \(\mathbb F_{71}\). Te warunki i skończone wyliczenie wystarczają do obu wierszy. [Małe moduły](../lean/MagicSquareResearch/Circle3721Masks.lean) · [Warstwa przy 71](../lean/MagicSquareResearch/Circle3721Ramified.lean) · [Pełna lista](../lean/MagicSquareResearch/Circle3721Classes.lean)

Niech \(F_d\) oznacza odciętą podwojenia. Jeżeli wszystkie trzy różnice przy \(X\) są dodatnimi kwadratami, dodatnie pierwiastki wyznaczają wymierną połowę. Klasa \((1,71,71)\) przechodzi do klasy trywialnej po translacji przez \((0,0)\). Dla \((1,61,61)\) działa sieczna przez \((900,54900)\), punkt rzędu cztery. W obu przypadkach otrzymujemy nową całkowicie rozszczepioną odciętą \(s\) z \(F_d(F_d(s))=F_d(X)\). [Translacje i sieczna](../lean/MagicSquareResearch/Circle3721Translate.lean)

Dla rozszczepionego \(X\) o nieujemnej waluacji redukcja modulo 32 wymusza \(v_2(X)=0\) albo \(v_2(X)\ge4\). Wzór na podwojenie daje \(v_2(F_d(X))<0\), a dla każdej odciętej o ujemnej waluacji \(v_2(F_d(X))=v_2(X)-2\). Nieujemna liczba \(-v_2(F_d(s))\) byłaby zatem o dwa mniejsza niż \(-v_2(F_d(X))\). Wybór najmniejszej możliwej wartości wyklucza nieskończone połowienie. [Zakończenie zejścia](../lean/MagicSquareResearch/Circle3721Dyadic.lean)

## Plansza i audyt

Na okręgu \(z^2+w^2=1\) indywidualny test \(1\pm1320w/3721\) pozostawia cztery punkty osiowe. Dołączenie \(1\pm3479z/3721\) pozostawia dokładnie \((0,\pm1)\). Każdy pierwotny trójkąt całkowity o przeciwprostokątnej 3721 ma nogę o wartości bezwzględnej 1320. Po podzieleniu kwadratów narożnych całkowitej planszy przez kwadrat jej środkowego pierwiastka test indywidualny wymusza zerową nogę drugiego trójkąta. Jego pierwotność daje przeciwprostokątną 1, więc środek planszy to \(61^2\). [Most do planszy](../lean/MagicSquareResearch/Circle3721Board.lean)

Niech \(A=T.a\,S.a\) i \(B=T.b\,S.b\) będą przesunięciami narożników od środka. Wszystkie dziewięć pól jest dodatnimi kwadratami dokładnie wtedy, gdy \(e=61\) oraz \((A,B)\) ma jedną z czterech wartości \((\pm1320,0),(0,\pm1320)\). Przykładowo trójkąty \((3479,1320,3721)\) i \((0,1,1)\) dają \((0,1320)\). Zmiana znaku jednostkowej nogi i zamiana nóg w obu trójkątach dają pozostałe trzy możliwości. Na każdej takiej planszy występują tylko \(49^2,61^2,71^2\), a jedno z naroży powtarza środek. Obejmuje to oba porządki trójkątów. W oficjalnym problemie o dziewięciu różnych kwadratach można więc wymagać, aby obie pierwotne przeciwprostokątne były różne od 3721. [Pełne włókno całkowitej planszy](../lean/MagicSquareResearch/Circle3721Grid.lean) · [Twierdzenie o problemie upstream](../lean/MagicSquareResearch/Circle3721Endpoint.lean)

Audyt obejmuje klasy obu skrętów, zakończenie zejścia, pełną implikację izogenii i twierdzenie o planszy. Wszystkie te wyniki sprawdza kernel Lean. Obliczenie rangi i torsji z wcześniejszego etapu zachowuje wartość niezależnej kontroli. [Audyt](../evidence/logs/Circle3721Audit.log) · [Sumy kontrolne](../evidence/Circle3721.sha256)
