FROM eclipse-temurin:27-jdk
WORKDIR /app

COPY . .
RUN javac -encoding UTF-8 compiler.java

CMD ["java", "compiler"]