# Dwie kwartyki dla rodziny trójkątów z kwadratowymi narożnikami

Niech \(\operatorname{corners}(q)\) oznacza, że \(1-q\) i \(1+q\) są kwadratami w \(\mathbb Q\). Dla każdego pierwszego trójkąta, którego znormalizowana noga \(k\) spełnia ten warunek, ta sama transformacja rzutowa zamienia obie kwartyki. Liczbę skrętów do sprawdzenia ograniczają czynniki pierwsze przeciwprostokątnej i drugiej nogi. Dla \((3479,1320,3721)\) wystarczają dwa skręty rangi zero. Dla \((12593,31824,34225)\) oba znaki klasy \(1\) dopuszczają punkt nieosiowy na pierwszej kwartyce.

## Parametryzacja i sprzężenie

Oznaczmy \(H(u,v)=(u^2+v^2)^2\), \(F(u,v)=uv(v^2-u^2)\). Warunek \(\operatorname{corners}(k)\) zachodzi dokładnie wtedy, gdy \(kH(u,v)=4F(u,v)\) dla pewnych względnie pierwszych \(u,v\in\mathbb Z\) różnej parzystości. Pierwiastki narożników mają postać \((v^2-u^2\pm2uv)/(u^2+v^2)\). W drugą stronę, wybór nieujemnych \(P,Q\) z \(P^2=1+k,\ Q^2=1-k\) daje skończony parametr \(t=(P-Q)/(2+P+Q)\). Gdy po skróceniu obie jego współrzędne są nieparzyste, połowa ich sumy i połowa różnicy dają pierwotną parę różnej parzystości dla tego samego \(k\). Niech \(a=(v^2-u^2-2uv)(v^2-u^2+2uv)\). Dwukrotne zastosowanie parametryzacji pitagorejskiej daje pierwotny trójkąt \((|a|,|4F|,H)\). [Parametryzacja](../lean/MagicSquareResearch/CircleVariableSplit.lean) · [Pierwotność](../lean/MagicSquareResearch/CircleVariableSplitFamily.lean)

Wybierzmy drugą pierwotną parę \(m,n\) z \(kwH(m,n)=4F(m,n)\). Przyjmijmy
\[
 C_{u,v}(m,n)=(v^2m^2-u^2n^2)(u^2m^2-v^2n^2),\qquad C=C_{u,v},\quad D=C_{v-u,v+u}.
\]
Iloczyn \(CD\) jest równy \((F(u,v)H(m,n))^2-(H(u,v)F(m,n))^2\). Dla \(F(u,v)\ne0\) jest kwadratem dokładnie wtedy, gdy istnieje wymierne \(z\) spełniające \(z^2+w^2=1\). Pierwiastkiem jest wówczas \(zF(u,v)H(m,n)\), więc każde rozgałęzienie daje \(z=0\). Transformacja \(T(m,n)=(m+n,n-m)\) działa według wzorów
\[
 (C,D)\longmapsto(-D,-16C),\qquad (H(m,n),F(m,n))\longmapsto(4H(m,n),-4F(m,n)).
\]
Zamienia więc wspólne skręty \(d\) i \(-d\), a zarazem \(w\) i \(-w\). Wyznacznik \(T\) wynosi 2. Jeśli oba nowe parametry są parzyste, podzielenie ich przez 2 dzieli obie kwartyki przez kwadrat 16. Tożsamości jednorodne obejmują biegun \(m=n\) i nieskończoność \(n=0\) przekształcenia \(t\mapsto(t+1)/(1-t)\). Przy \(k=0\) test indywidualny przechodzi cały drugi okrąg. Poniższe kryterium dotyczy trójkątów niezdegenerowanych. [Tożsamości kwartyk](../lean/MagicSquareResearch/CircleVariableSplit.lean) · [Zmiana znaku](../lean/MagicSquareResearch/CircleVariableSplitFamily.lean)

## Ograniczenie liczby skrętów

Poza rozgałęzieniem istnieje bezkwadratowe \(d\in\mathbb Z\) ze znakiem, dla którego \(dC,dD\) są kwadratami całkowitymi. Każda liczba pierwsza dzieląca \(d\) dzieli obie kwartyki. Po jednym czynniku liniowym każdej z nich znika modulo tę liczbę pierwszą, a para \((m,n)\) jest wciąż niezerowa modulo tę liczbę. Musi więc zniknąć wyznacznik odpowiednich form liniowych. Każdy z szesnastu wyznaczników jest, z dokładnością do znaku, równy \(h_0=u^2+v^2\) lub \(v^2-u^2\pm2uv\). Stąd \(|d|\mid |h_0a|\). Dla pierwotnego trójkąta \((|a|,|b|,h)\) zachodzi \(h=h_0^2\). Ograniczenie można zatem odczytać z trójkąta bez wyboru jego parametryzacji. [Dowód podzielności](../lean/MagicSquareResearch/CircleVariableSplitSupport.lean)

Iloczyn \(h_0a\) jest nieparzysty. Dwa testy kwadratowości wymuszają \(d\equiv\pm1\bmod 8\). Jeżeli \(5\nmid h_0\), to również \(5\nmid h_0a\) i \(d\equiv\pm1\bmod 5\). Przy \(s=\omega(|h_0a|)\) jest co najwyżej \(2^s\) wartości \(|d|\). Dokładniejszy rachunek wynika z multiplikatywności tych charakterów. Jeżeli ich ranga nad \(\mathbb F_2\) na zbiorze dzielników pierwszych wynosi \(r\), filtry przepuszczają \(2^{s-r}\) iloczynów. Przy \(5\mid h_0\) uwzględniamy tylko charakter modulo 8. Warunek \(s-r\le1\) daje najwyżej dwie krzywe, niezależnie od wielkości trójkąta. Dla każdej wartości \(|d|\) można oddzielnie wybrać znak. [Warunki lokalne](../lean/MagicSquareResearch/CircleVariableSplitLocal.lean) · [Połączenie warunków](../lean/MagicSquareResearch/CircleVariableSplitFamily.lean)

Niech \(g=2uv,\ K=dgh_0\). Dla \(s^2=dC\) mamy
\[
 x=K\frac{vm-un}{um-vn},\qquad y=K\frac{(v^2-u^2)s}{(um-vn)^2},\qquad
 y^2=x(x-dg^2)(x-dh_0^2).
\]
Przy \(um=vn\) zachodzi \(C=0\). Poza rozgałęzieniem \(y\ne0\). Cztery relacje \(x=K,\ x=-K,\ vx=uK,\ ux=vK\) dają kolejno \(m=-n,\ m=n,\ m=0,\ n=0\). Wszystkie wymuszają \(w=0\), a transformacja \(T\) permutuje te cztery kierunki. Jeżeli dla jednego znaku każdej dopuszczalnej klasy są to jedyne możliwe odcięte przy \(y\ne0\), to \(\operatorname{corners}(kw)\) na drugim okręgu zachodzi dokładnie w czterech punktach osiowych. Tę wystarczającą przesłankę Lean nazywa \(\mathrm{CoversAxes}\). [Ogólne kryterium](../lean/MagicSquareResearch/CircleVariableSplitCriterion.lean)

## Włókno o przeciwprostokątnej 3721

Dla \((u,v)=(5,6)\) mamy \(|a|=3479=7^2\cdot71,\ b=1320,\ h=3721=61^2\). Test modulo 8 usuwa iloczyny zawierające 61. Test modulo 5 usuwa iloczyny zawierające 7. Pozostają \(|d|=1,71\). Wybieramy oba znaki ujemne na krzywych \(y^2=x(x-3600d)(x-3721d)\). [Redukcja włókna](../lean/MagicSquareResearch/CircleVariableSplit3721.lean)

| \(d\) | Przedział rangi | Torsja nad \(\mathbb Q\) | Odcięte przy \(y\ne0\) |
|---:|:---:|:---:|:---:|
| \(-1\) | \([0,0]\) | \(C_4\times C_2\) | \(-3660,3660\) |
| \(-71\) | \([0,0]\) | \(C_2\times C_2\) | brak |

PARI/GP 2.17.4 wyznaczył obie granice rangi i pełną torsję. Skrypt wylicza wszystkie elementy obu grup, łącznie z punktem w nieskończoności. Lean przyjmuje wynik o odciętych jako jawną przesłankę \(\mathrm{Points3721}\). Wyprowadza z niej cztery punkty osiowe dla indywidualnego testu \(1320w/3721\), a po dołączeniu testu \(3479z/3721\) dokładnie \((z,w)=(0,\pm1)\), bez ograniczenia wysokości. Przy \(z=0\) wartości narożników wynoszą \((49/61)^2,(71/61)^2\). Przy \(w=0\) para komplementarna zawiera \(242/3721\). [Kod GP](../evidence/CircleVariableSplit3721.gp) · [Wynik GP](../evidence/logs/CircleVariableSplit3721GP.log) · [Audyt Lean](../evidence/logs/CircleVariableSplitAudit.log)

Niezależną kontrolę daje iloraz produktowy \(Y^2=X(X-1320^2)(X-3721^2)\), również rangi zero. Dla pierwiastków narożników \(P,Q\) podniesienie daje \(X=1320^2w^2,\ Y=1320^2\cdot3721\,wzPQ\). Jedyna wymierna odcięta w otwartym przedziale \(0<X<1320^2\) wynosi 900482 i leży ściśle między \(948^2\) a \(949^2\). Na tym konkretnym włóknie także prostszy test produktowy wyklucza wnętrze. [Obliczenie kontrolne](../evidence/logs/CircleVariableSplit3721GP.log)

## Kontrprzykład dla pojedynczej kwartyki

Weźmy \((u,v)=(4,13)\), czyli \((a,b,h)=(12593,31824,34225)\). Dla każdego znaku klasy \(1\) istnieje pierwotny parametr z \(0<w<1\), \(\operatorname{corners}(kw)\) i \(dC=s^2\).

| \(d\) | \((m,n)\) | \(w\) | \(s\) | \(dD\) |
|---:|:---:|:---:|---:|---:|
| \(1\) | \((16,69)\) | \(834405500/981641271\) | 162316 | 422355384801 |
| \(-1\) | \((4,5)\) | \(171125/371501\) | 3024 | 15409471 |

W obu wierszach \(dD\) i \(1-w^2\) nie są kwadratami wymiernymi. Przykład obala twierdzenie, że dla każdego trójkąta można dobrać znak klasy \(1\), dla którego już sama pierwsza kwartyka wymusza oś. Lean dowodzi również \(\neg\mathrm{CoversAxes}(4,13)\) przez jawne punkty obu krzywych eliptycznych. Istnienie nieosiowego rozwiązania obu kwartyk tego włókna pozostaje otwarte. [Świadkowie i negacja kryterium](../lean/MagicSquareResearch/CircleVariableSplitCounterexample.lean)

Odrębne przeszukanie objęło wszystkie różne dodatnie przesunięcia generowane przez pierwotne \(0<u<v,\ u^2+v^2\le100000\), z pominięciem \(24/25,\ 120/169,\ 240/289\) na obu pozycjach. Z 15 916 przesunięć sprawdzono wszystkie ścisłe ilorazy \(0<w=k'/k<1\). Po filtrach lokalnych 83 przypadki wymagały dokładnego testu pierwiastka. W żadnym \(1-w^2\) nie było kwadratem. Granica dotyczy obu parametrów generujących. [Kod wyszukiwania](../evidence/CircleVariableSplitSearch.py) · [Wynik](../evidence/logs/CircleVariableSplitSearch.log)
